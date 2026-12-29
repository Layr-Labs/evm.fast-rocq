From Candidate Require Import ProofBatch0130 ProofBatch0054 ProofBatch0104 ProofBatch0090 ProofBatch0067 ProofBatch0069 ProofBatch0057 ProofBatch0079 ProofBatch0077 ProofBatch0070 ProofBatch0055 ProofBatch0040 ProofBatch0047 ProofBatch0072 ProofBatch0011 ProofBatch0068 ProofBatch0115 ProofBatch0078 ProofBatch0103 ProofBatch0085 ProofBatch0006 ProofBatch0075 ProofBatch0105 ProofBatch0000 ProofBatch0034 ProofBatch0080 ProofBatch0039 ProofBatch0007 ProofBatch0093 ProofBatch0051 ProofBatch0114 ProofBatch0023 ProofBatch0001 ProofBatch0046 ProofBatch0056 ProofBatch0024 ProofBatch0049 ProofBatch0065 ProofBatch0002 ProofBatch0074 ProofBatch0013 ProofBatch0003 ProofBatch0025 ProofBatch0052 ProofBatch0083 ProofBatch0036 ProofBatch0021 ProofBatch0029 ProofBatch0012 ProofBatch0076 ProofBatch0112 ProofBatch0126 ProofBatch0062 ProofBatch0071 ProofBatch0020 ProofBatch0073 ProofBatch0063 ProofBatch0120 ProofBatch0129 ProofBatch0125 ProofBatch0043 ProofBatch0113 ProofBatch0044 ProofBatch0089 ProofBatch0111 ProofBatch0095 ProofBatch0014 ProofBatch0042 ProofBatch0122 ProofBatch0091 ProofBatch0084 ProofBatch0092 ProofBatch0121 ProofBatch0018 ProofBatch0058 ProofBatch0035 ProofBatch0004 ProofBatch0123 ProofBatch0022 ProofBatch0127 ProofBatch0081 ProofBatch0066 ProofBatch0128 ProofBatch0082 ProofBatch0100 ProofBatch0124 ProofBatch0094 ProofBatch0053 ProofBatch0009 ProofBatch0019 ProofBatch0041 ProofBatch0045 ProofBatch0026 ProofBatch0010 ProofBatch0059 ProofBatch0038 ProofBatch0032 ProofBatch0064 ProofBatch0031 ProofBatch0118 ProofBatch0086 ProofBatch0088 ProofBatch0116 ProofBatch0087 ProofBatch0096 ProofBatch0098 ProofBatch0097 ProofBatch0005 ProofBatch0060 ProofBatch0101 ProofBatch0099 ProofBatch0102 ProofBatch0106 ProofBatch0108.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE Require Parameters.

Module Qcb4.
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

Import QboQ Qc95 QGO.
Theorem YihF {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop):
(forall p k,Y76 cut st item p k ->Y p k) ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
Yih4 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(YhdT s dir X Y) /\YDR s h buf X/\Yav X item/\Yav(YZ st)item).
Proof.
intros Subset L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&
Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns.
pose proof(Yd0 s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh2D s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->YU b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YBW s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YU in*;lia.
- assert(oo=os)by(apply(Yhp s h h bs _ _ _ B0 Block);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yhp s h h tx _ _ _ T0 Tx);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(Yhp s h h msg _ _ _ W0 Warm);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YU in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(Subset p k(or_introl Seg)))|exact(proj2(proj2(proj2(Order p k(Subset p k(or_introl Seg)))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya7 s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YuU s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(YQV s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(YcA s h _ _ _ _ Rq Bq Wq b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(Subset p k(or_intror(conj Seg High)))).
Qed.

Theorem YihG {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y76 cut st item in
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(YhdT s dir X Y) /\YDR s h buf X/\Yav X item/\Yav(YZ st)item).
Proof.
exact(YihF cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y76 cut st item)(fun _ _ J=>J)).
Qed.

Lemma YihH {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Y:word 64->N->Prop):
(forall p k,Y76 cut st item p k ->Y p k) ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
Yih4 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->
exists X,YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(YhdT s dir X Y) /\
YDR s h buf X/\Yav X item/\
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YU b len buf 64) /\
Yjr s bs tx msg owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->forall b n,YZ ix b n ->X b n).
Proof.
intros Subset owns L PL B O A K F0 H R.
destruct(Yh2I s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H
(YihF cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y Subset L PL B O A K F0 H R))
as(X& (Reg&Live&Gap&_) &Bounds&Cover&_&Ic&_).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End Qcb4.

Module Qcb5.
Import Qw7 Qjz.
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
Import Qjg QbNV Qbd QbR Qar QY QboB Qb9 QgE Qn6 Qara QaxV Qaq Qas Qaz QbnS Qbnd QaQ Qcaz Qcak Qcb0 QHo Qcaj Qad QaR.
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
Import QaA Qpf Qbq9 QboH Q8n QHB QboZ Qboa QeG Qar QA0 QT Q95 QU QbG Qan Qbo9 Qy4 Qbnl Qa8 Qai QJ Qb9 QN QG Qvo Qy6 QtW Qcj Qd0 QcL Qcb4 QbnR QboE.
Open Scope N_scope.

Theorem YihI {F}(cut:word 64)(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item r st:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ydm en bs tx buf arr msg owns X ->
Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
Yo en hp ->Yoj en hp bo bo bs r ->
Yg3 en ws bs pl cut X item ->
Y3V cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
(forall p k,YdG cut item p k ->YLN buf tx packet p k) ->
Yih5 cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
Yh28 en hp bs tx arr buf msg dir packet X(Yvi en sources)r item.
Proof.
intros owns Work(Lo&Hi)End L PL B0 O Floor Buf Tx0 H Ret
(_&_&_&_&_&_&Loc&Owned) (HighPeer&_&Group)Bands Res.
assert(Reg:YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yh10 en bs dir packet X item)).
{ destruct Group as(Runtime&h&ps&rs&zs&os&fs&ix&P&D&Bl&Tr&G&Strong&Sep&Name&Width&Low&Ready&Apart&Scratch&Safe&Fl&Bound&Regions& (Heat&Own&Far) &Last).
split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Own|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_&E)|U];[now left|right].
exact(conj(Owned p k(conj J U))(Far p k(conj J U))). }
pose proof(Yh11 en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia)Floor ltac:(lia)H Ret)as Private.
pose proof(YihG cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B0 O Buf Tx0 ltac:(lia)H Res)
as((h&os&fs&warm&Ptr0&_&_&Bt&Tf&Fm&_&_&_&_&Bl&Tr&Wa&Gr&_) &top&ps&rs&zs&os0&fs0&ix&P&_&_&_&_&_&_&Name&_&_&Ready0&_&_&_&_&_&_& (_&Protect) &_).
assert(h=hp)by(unfold Yo in Ptr0,H;rewrite H in Ptr0;now injection Ptr0);subst hp.
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
destruct(Protect ix Name Ready0)as(_&_&Away&_).
destruct Ret as(_& (_&Field) &_&_&_&R&_).
destruct Res as(_&_&_&_&_&Order&_).
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n buf+64 ->
forall p k,YZ item p k ->YU b len p k).
{ intros b len L0 U p k Seg;destruct(Loc p k Seg)as[(_&E)|High];[right;lia|].
pose proof(proj1(Bands p k(conj Seg High)));left;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->Yav(YZ q)item).
{ intros q I b len p k S J;apply(Away b len p k);[do 7 right;exists os,fs,warm,q;exact(conj Bl(conj Tr(conj Wa(conj Gr(conj I S)))))|exact J]. }
right.
split.
{ destruct(YDw _ _ _ 6%nat YaF Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj en bs 72=Word(Yx q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(Ya7 en h h q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(YDt _ _(Rows r I)). }
split;[intros b len p k(-> & ->)J;apply Band;[lia|lia|exact J]|split].
- intros b len p k[Peer|(h0&q&Ready&Slot&Seg)]Piece.
+destruct(Yh12 en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]];try solve[apply Band;[lia|lia|exact Piece]].
*apply(Away _ _ p k);[right;left;auto|exact Piece].
*apply(Away _ _ p k);[right;right;left;auto|exact Piece].
*apply(Away _ _ p k);[do 6 right;left;left;auto|exact Piece].
*apply(Rows q I _ _ p k);[left;auto|exact Piece].
+destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yj en tx 32=Word(Yx src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya7 en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- split;[|exact Private].
intros b len Lower[Scope|[(-> & ->)|(h0&old&r72&fresh&Ptr&B&B72&T&Rd&Keep)]]p k Piece.
+destruct(Loc p k Piece)as[(_&E)|U];[right;lia|exact(proj1(HighPeer p k(conj Piece U))b len Scope)].
+apply Band;[lia|unfold Yc6;lia|exact Piece].
+assert(E:old++[r72]=os).
{ refine(Yhp en h0 h bs(block_rows++[YaF]) (old++[r72])os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(Yhp en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q&I&Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
1:apply(Away _ _ p k);[right;left;auto|exact Piece].
refine(Rows q _ b len p k Seg Piece).
rewrite<-E,<-G;repeat rewrite in_app_iff in*;tauto.
Qed.
End Qcb5.

Module Qcb6.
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
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem YihJ(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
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
Yh32 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgS pl bo)X sources.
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
intros q N Q;exact(proj1(proj2(proj2(Protect q N Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
destruct(Yh2I u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu Regions)
as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(Ykc input ctxt s0 k sys Yco u D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YFR input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(YihE cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)
as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yh2I u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu
(YihG cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here))
as(Y& (_&Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(Yh2I before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Ptr
(YihG cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before))
as(Y& (_&Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh2p before top Y b len ->Y b len \/YZ st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Ya7 before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
exists Y;refine(Yh2q input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(YgS pl bo)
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
End Qcb6.

Module Qcb7.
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

Definition YPU(cut:word 64)st item(extra:word 64->N->Prop)p k:=
Y76 cut st item p k \/extra p k.

 
Definition YihK {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:=
Yih4 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(YPU cut st item extra) /\
Yav extra st/\Yav extra item/\
(forall p k,extra p k ->w2n buf+64<=w2n p/\w2n p+k<=w2n tx).

Lemma YihL {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YPU cut st item extra in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
YihK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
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
End Qcb7.

Module Qcb8.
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
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qc88 QOv Qfn QM9 QtW Qboy QIP QAJ.

Import Qc93 Qc94 Qb6U QdV QboQ Qkj QGO Qae QQ Qb4O Qa5 Qcj Qb9.
Import list.

Import Qc95 Qc96 Qb4N Qxb Qab QU Qaa Qes QG QJ Qah Qb6A Q95 QcL.
Import SourceSemantics.
Open Scope N_scope.

Theorem YihM {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)h ws st item ret extra:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhF true)s ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->
YihK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
YbU s h ws item ->
evaluate(YhF true,s)=(Some(panSem.Return ret),t) ->
exists next,YihK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra/\Yb8 extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(YihL cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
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
End Qcb8.

Module Qcb9.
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
Import QaA QboU QbR Qxb Qar Qcv QT Qah Qau QbG Qan Qaj QfQ QQ QcB Qab Qai Q2b Qao QJ Qac Qcq Qaa Qaq Qas QG Qaqe Qb9B Qarp Qad Qae.
Open Scope N_scope.

Import QbNN Qcd Qaxi QbnQ Qpf Qw7 QbSv Q95 Qa5 QbNV QcL.

Import Qc96 Qc95 QboQ Qboe Qbq8 QboV Qkj.

Theorem YihN(cut:word 64)input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:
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
YihK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YihK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra/\
YbU t top ws next/\Yg3 t ws bs pl cut(YgN s t X)next/\Yb8 extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(YihL cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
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
End Qcb9.

Module QcbA.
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
Import Qc85 Qc92 Qc97 Qc98.
Theorem YihO {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
mapped s ->
YihK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
YihK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M(R&Other)A B G D E Keep.
split;[|exact Other].
exact(Yih8 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(YPU cut st item extra)(fun _ _ J=>or_introl J)M R A B G D E Keep).
Qed.

Theorem YihP(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:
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
YihK cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
Yg3 en ws bs pl cut X item ->Yo en hp ->YbU en hp ws item ->
w2n ws+40<=w2n bs ->Ya9 start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next st',Yg3 t ws bs pl cut(YgN en t X)next/\
YihK cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra/\Yb8 extra en t.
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
exact(YihO cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra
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
destruct(YihM cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra
M Base Root L PL B O A K F0 H Low Align LocalK(conj R1 Static)CacheU Ev)as(st' &New&K2).
exists item,st';split.
{ refine(YOL last t ws bs pl cut _ item L E _).
exact(Ywx last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(Yl t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite(K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(YihO cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra
(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaO _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YihN cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra
Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB(conj R1 Static)Mark ltac:(lia))
as(top&next&P&Al' &Grow&Rmid&WC&DM&Km).
assert(ClearNext:forall p l,YdG cut next p l ->YU buf 64 p l).
{ destruct(proj1 Rmid)as(_&_&_&_&_&OrderM&_).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof(proj1 Rmid)as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(YihO cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra
(YQ _ _ _ _ Mark(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K
(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yih2 start u last top buf rv bs cut st ws pl(YgN before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)ltac:(lia)ClearNext
Align LocalK(YOL mid u ws bs pl cut _ next L Exit DM)(YwB mid u top ws next Exit WC)
Name' Size(Qaxk.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
destruct(YihM cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra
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
exact(YihO cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra
(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End QcbA.

Module QcbB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc86 Qc87 Qdf QBh Qjz Qad Qem Qaq QkI Qez Qty Qd7.
Open Scope N_scope.

 
Lemma YihQ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns other
(lefts rights:word 64->N->Prop):
let Guard:=fun area:word 64->N->Prop=>fun _:word 64=>fun ps rs zs=>
forall p l,area p l ->Ycw ps rs zs p l in
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Guard lefts) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first other(Guard rights) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(Guard(fun p k=>lefts p k \/rights p k)).
Proof.
intros Guard(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &Less) &IX)
(_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yo in A,H;rewrite A in H;now injection H);subst h.
pose proof(Yham s hp dir parts b records t zones y D Dir)as Joint.
pose proof(Yhaj parts b records t zones y)as Both.
assert(Ret:forall p l,Ycw parts records zones p l ->
Ycw(joined_parts parts b)(Yhah records t)(Yhad zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(Yhah records t),(Yhad zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L&M&N0);split;[exact L|split].
+intros ad[R _];exact(M ad R).
+intros ad k p l[R _] [(q&i&Z&U&V)_];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|].
+destruct Warm as(M&warm&Rows&Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R&P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+intros p k[L|R];[exact(Ret _ _(Less p k L))|apply Both;right;exact(More p k R)].
Qed.
End QcbB.

Module QS3.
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

Definition YihR {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64)item(extra:word 64->N->Prop) :=
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra
(fun _ ps rs zs=>forall p l,extra p l ->Ycw ps rs zs p l) /\
(forall flag h r,Yo s h ->FLOOKUP(globals s)(Yag flag)=Some(ValWord(Yx r)) ->
YaB s h r ->Yav extra r) /\
Yav extra item/\
(forall p k,extra p k ->w2n buf+64<=w2n p/\w2n p+k<=w2n tx).

Lemma YihS {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
w2n arr+128<=w2n buf ->
Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
YihR s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
YihK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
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
End QS3.

Module QcbC.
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

Import QS3.

Lemma YihT {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
YihK cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
Yih5 cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\
YihR s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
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
End QcbC.

Module QTg.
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
Import Qc99 Qc9A QbqA QboQ QOv Qw7 Qboe QNV.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Definition YihU {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra:=
88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yg3 s ws bs pl cut X item/\
((forall p k,YdG cut item p k ->YLN buf tx packet p k) /\
YigV mid ws bs pl cut tx item) /\
Y3V cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\
YihR s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.

Theorem YihV(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:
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
YihR en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
Yb8 extra en t/\
YihU cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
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
pose proof(YihS cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(YihP cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(YdG cut item)ws item st addr hp rv t extra Above Below
D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next&st' &Result&Returned&Keep).
split;[exact Keep|].
destruct(YihT cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New&PostWatch).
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
End QTg.

Module QcbD.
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
Import QaA Qpf Qw7 Q8n QbR Qar Qem QbG QboB Qy4 QBh Qjz QaR Qaq Qas Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QNV Qfn QRc QV4 Qcj Qvo Qkj QCn QaI QtW.




 
Import Qc8i Qcak Qboe Qb9.
Lemma YihW {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u extra=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
YihU cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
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
YihU cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros owns Reg(L&w&item&W&Data&Clear& (Peer&Rt&C) & (Watch&IndexGap&Cache&Band)) (Initial&Cov&_)Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,Yo s h ->forall p l,YdG cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
assert(Carry:YihR t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched).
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
End QcbD.

Module QcbE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QaA Qtc QbR QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QYf Qjz Qem.

 
Lemma YihX {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64->N->Prop):
Yl t=Yl s ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>forall p l,extra p l ->Ycw parts records zones p l) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>forall p l,extra p l ->Ycw parts records zones p l).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)].
assert(Move:forall h reg rs,YcY s h reg rs ->YcY t h reg rs).
{ intros h reg rs G;eapply YkD;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YAC _ _ _ _ _ _) /\ _=>split;[|exact SlabE]end.
all:try match goal with|- _/\ YAC _ _ _ _ _ _=>
split;[exact Packet|eapply Yeb4;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yt1 s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.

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

Lemma YihY {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
Yl t=Yl s ->
YihU cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
YihU cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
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

Definition YihZ {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=
forall mid sources watched,
YihU cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
YihU cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.

Lemma Yiha {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:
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
YihZ cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources watched Payload.
pose proof Payload as(_&ws&item&_&_&_& (_&Rt&C) &_).
assert(Bounds:forall h,Yo s h ->forall p l,YdG cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
intros x P p l J;unfold Yo in H,P;rewrite H in P;injection P as<-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow&Name&_).
exact(YihW cut mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched
Payload Loop Work Order Grow D B Kept Name(fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QcbE.

Module QUn.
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

Import QaA QT4 QHB Qc8h Qbd QbR QeG Qc3r Qar Qjw Qaxe QA0 QhV QY QT Qah Q95 QU Qau QbG Qan QZ QI1 Qaj Qg6 QfH QxP Qb66 QCS Qc42 Qc3s Qc43 Qbo9 QboB Qc44 Qy4 Qbnl QQ QmF Qbb Qc4O Qai QdA Qbs Qaf QJ QaV Qac Qb9 QcbE QHo QgE Qjz Qn6 Qara Qeu Qay0 Qaa QaI QN Qaq Qas QG QAB Qaz Qvo Qc4A Qaxf Qaxt Qkj Qy6 QboA Qaxk Qc45 QbpE Qc47 QvW QtW Qc46 QxF Qc48 Qc8n QnM Qc8l Qc4R QrN QsX Qad Qcj.
Open Scope N_scope.


Definition Yihb {F}(cut:word 64)(scan u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(X:word 64->N->Prop)sources(watched:word 64->N->Prop) :=
YihU cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\
(forall p k,watched p k ->X p k) /\Yb8 watched scan u.

Theorem Yihc {F}(cut:word 64)(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Carry X u) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb8 X u v ->Tables X u ->Tables X v ->Ydm u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YihZ cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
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
assert(Effect:YihZ cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yiha cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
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
assert(Effect:YihZ cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yiha cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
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

Theorem Yihd(cut:word 64)(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N)(watched:word 64->N->Prop):
let Carry:=fun X u=>Yic u hp sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\Yihb cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))in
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
refine(Yihc cut initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YSt u v hp sources X E R)|split;[exact(YVE u v bs bo buf _ E P)|split;[exact(conj(Yhd0 scan u v bs tx sources E St)(YEP scan u v bs tx Mark(YLB u v bs tx E)))|]]].
split;[intro Seed;exact(Yh5h u v msg E(Hdr Seed))|split;[exact(conj(YihY cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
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

 

 
Theorem Yihe(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\Yihb cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached Yb3 scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydm s bs tx buf arr msg owns X ->Yihb cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Yni s tx addr) ->
YVd start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvi s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables(YgN s t X)t ->Ydm t bs tx buf arr msg owns(YgN s t X) ->
Yic t hp0 sources(YgN s t X) ->
Yihb cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgN s t X)sources watched) ->
evaluate(Yb3,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(Yihd cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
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
End QUn.

Module QVU.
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

Import QaA QHB Qboc QeG Qar QA0 QhV QT Qah QbG Qan QI1 Qaj Qg6 QfH QxP Qy4 QQ Qa8 QmF Qai Qaf QJ Qcb6 QTg QUn QHo Qaa QN Qaq QG QAB Qm1 Qaz Qvo Qaxt QvW QtW QxF QfP Qd0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yihf(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let wanted:=YgS pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\Yihb cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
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
refine(Yihe cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _ Run Cut).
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
exact(YihJ cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(YihV cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.


Theorem Yihg(cut:word 64)input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let wanted:=YgS pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\Y3W cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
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
pose proof(Yihf cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo
(fun _ _=>False)D Sys At U Pair Key)as Step.
assert(Start:Inv scan)by exact Entry.
destruct Start as(((X&Ts&Work&Rows&Peers&Marks&Hdr& (L&w&item&W&Data&Band&High) &Rest) &Sep) &Obs).
specialize(Step ltac:(split;[split;[exists X|exact Sep]|exact Obs];
refine(conj Ts(conj Work(conj Rows(conj Peers(conj Marks(conj Hdr(conj _ Rest)))))));
split;[|split;[intros p k0 J;contradiction|intros p k0 a J;contradiction]];
split;[exact L|exists w,item];refine(conj W(conj Data(conj Band(conj High _))));
split;[|split;[intros flag h r P N R b l c m J;contradiction|split;[intros b l c m J;contradiction|intros b l J;contradiction]]];
destruct High as(_&Rt&_&hp&parts&records&zones&old&fresh&ix&
H&B&C&D0&E&F1&G&I&J&K&L0&M&N1&O&P&Q&R& (Heat&_) &IX);
split;[exact(Yej scan bs tx msg fence first _ _ Rt(fun _ _ A=>False_rect _ A))|exists hp,parts,records,zones,old,fresh,ix];
do 17(split;[assumption|]);split;[split;[exact Heat|intros p l A;contradiction]|exact IX])
Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut).
destruct Step as(((Y&Ty&Wy&Ry&Py&My&Hy& ((Ly&wy&next&World&Dy&By&HighY&_) &_) &RestY) &SepY) &ObsY).
split;[split;[exists Y|exact SepY]|exact ObsY].
refine(conj Ty(conj Wy(conj Ry(conj Py(conj My(conj Hy(conj _ RestY))))))).
split;[exact Ly|exists wy,next;exact(conj World(conj Dy(conj By HighY)))].
Qed.
End QVU.

Module QYu.
Import QBg Qac.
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

Import QaA QHB Qboc QeG Qar QA0 QhV QT Qah QbG Qan QI1 Qaj Qg6 QfH QxP Qy4 QQ Qa8 QmF Qai Qaf QJ Qcb6 QUn QHo Qaa QN Qaq QG QAB Qm1 Qaz Qvo Qaxt QvW QtW QxF QfP Qd0 QVU QGv Qcaj Qpf Qboe QbNV.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yihh input ctxt s0 k sys scan last final ws baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let cut:=Ydz arr in
let wanted:=YgS pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\Y3W cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->Inv scan ->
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
Inv last/\exists next,Yg3 final ws bs(n2w 88)cut
(fun p k=>YU p k packet 96)next.
Proof.
intros D start Sys At U Pair cut wanted owns Tables Inv Key Entry Floor BoArr ArrBuf BufTx Al Selected Directory Ord KeyBo Nib SP PL Room Size Warm Time Run Cut W Exit.
pose proof Ord as(BsKey&_).
assert(Min:sourceBase<=w2n bs/\88<=w2n pl).
{ unfold sourceBase;change(w2n YG)with 2701132496 in SP;lia. }
assert(End:w2n cut+176=w2n arr+128)by(apply YiPv;lia).
pose proof(Yihg cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo D Sys At U Pair Key Entry
ltac:(lia)Floor(proj1 Min)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia)BufTx Al Selected Directory ltac:(lia)KeyBo BoArr ArrBuf BsKey Nib SP PL ltac:(lia)ltac:(lia)Room Size Ord ltac:(lia)Warm Time Run Cut)as Done.
split;[exact Done|].
destruct Done as(((X&Ts&_&_&_&_&_& (Low&w&item&W0&Data& (Band&_) &_) &_) &_) &_).
rewrite W in W0;injection W0 as<-.
pose proof(proj1(proj1 Ts))as(h&_&_&_&_&_&_&_&TF&FM&_).
pose proof(YOL last final ws bs pl cut X item Low Exit Data)as Post.
exists item;refine(YigU final ws bs(n2w 88)cut item buf tx packet ltac:(lia)_).
destruct Post as(Start&Place&Slot&Width&Header&Ready&Loc&_).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QYu.

Module QWy.
Import QBg.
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

 
Lemma Yihi {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):
Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n) ->
YMu s dir tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->
YlL s bs bo buf X.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
Span Before Hi Above hp r ix Ptr(_& (_&Slot) &_&_&_&Ready&_)Name Width Live.
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybl s bs _ os YaF Block ltac:(apply List.in_or_app;right;now left))
as(xs&q&ys&Eq& (_&Field) &_).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq&Apart).
change(Yj s bs 72=Word(Yx q))in Field.
assert(r=q)by(apply(Ya7 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YU;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YU;lia.
Qed.

 
Theorem Yihj input ctxt s0 k sys scan last final ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let cut:=Ydz arr in
let wanted:=YgS pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\Y3W cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK scan u tx wanted/\YkE scan u tx in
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
Inv last/\exists next,Yg3 final ws bs(n2w 88)cut
(fun p k=>YU p k packet 96)next.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit.
pose proof(YiPE scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y4b scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yx ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yihi scan bs tx msg fence first bo buf dir owns(YdB sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhd1 scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Ybz scan msg ->Yms scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh5i scan msg dir tx Span ltac:(lia)). }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLB scan scan bs tx eq_refl))(conj Hdr(conj Payload(conj Link(conj Carry Tx))))))))).
- exact(conj(YGS scan scan tx wanted eq_refl)(YTT scan tx)). }
exact(Yihh input ctxt s0 k sys scan last final ws scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo
D Sys Path U P Key Initial Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit).
Qed.
End QWy.

Module QQU.
Import Qdr QBg QDA Qw7 QY QZ Qaq QM3.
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

 
Theorem Yihk input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF(YdG(Ydz arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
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
exists mid,reached YbN b Yb3 mid/\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
Yj mid bs 32=Yj b bs 32/\account_snapshot b mid bs tx/\
Yg3 mid ws bs pl(Ydz arr) (YdG(Ydz arr)item)item/\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydm mid bs tx buf arr msg owns X/\
exists hp0 outer sources hp old fresh warm,
Yo tailfin hp0/\Yix tailfin tx hp0 outer sources/\
Yic tailfin hp0 sources(YdB sources) /\
(forall w q,YaC en w q ->Yav(YdB sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
Ygl tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall row,List.In row sources ->Yau row=32 ->
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yix mid tx hp0 outer sources/\
((forall row,List.In row sources ->Yau row=32 ->w2n packet+96<=w2n(Yx row)) /\
exists last rv,evaluate(Yb3,mid)=(Some(panSem.Return rv),last) /\
Yl final=Yl last/\clock final=clock last/\
(YcG b bs ->YcG last bs) /\
Yod b bs bo arr tx buf lo last/\
(forall a,YB tx 72 a ->memory last a=memory b a) /\
(YqQ mid last bs tx sources/\mark_step mid last bs tx) /\
YkE mid last tx/\
(exists Z,YkA last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\
Ydm last bs tx buf arr msg owns Z/\Yic last hp0 sources Z/\
YlL last bs bo buf(YdB sources) /\
Y3W(Ydz arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\

exists next,Yg3 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YU p k packet 96)next).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words.
assert(HighSeed:forall p k,High p k ->seed p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YeCd b final CodeB Run)as(first_head&mid&_&_&_&Site&_).
exists mid;split;[exact Site|].
destruct(history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)
as(Transport&StableB&_&SepMid&_&Link&Carry&Tx& (last&rv&Eval&Exit&Clock) &KeepBlock&_&_&_&
X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
split;[exact Transport|].
split.
{ unfold Yj;apply KeepBlock;right;unfold YB.
rewrite Yq by(pose proof(w2n_lt buf);lia);lia. }
split;[exact StableB|split;[exact MidData|]].
exists X;refine(conj Ext(conj RegX(conj WorkX _))).
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep(conj Directory _))))))))).
destruct Use as(Above&Use);split;[exact Above|].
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
destruct(Yihj input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo
D RootSys(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Site))U P Key(YdG(Ydz arr)item)X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Time Eval ltac:(lia)Name Exit)
as((((Z&Post&WorkZ&RowsZ&Geo&St&_&PayloadZ&LinkZ&CarryZ&TxZ) &_) &_&Snap) &Data).
exists last,rv;do 8(split;[assumption|]).
split;[exists Z;exact(conj Post(conj WorkZ(conj RowsZ(conj Geo PayloadZ))))|exact Data].
Qed.
End QQU.

Module QW6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qar QbG QsF QiC Qd5 QmF QAJ Qbp4 QFF Qac QzO QcZw QaR Qas QtW QKw Qad Qc4r QIP.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QAb QM3 Qs9 QGv QpL QcM Qaq Qcj.

Lemma Yihl(t en b:S)bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws:
YF2 item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaC en ws item ->
Ymi t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Ym8 bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
forall p len,seed p len ->
88<=w2n p/\24<=len/\(forall hp,Yo b hp ->w2n p+len<=w2n hp) /\
w2n arr+128<=w2n p/\YU p len packet 96/\
(w2n p+len<=w2n tx \/w2n packet+96<=w2n p).
Proof.
intros(h&outer&src&hp&old&fresh&warm&Parts&Ptr&_&Rows&_&_&_&_&Both)
Frame Live(_&_&_&_&Keys)Bands Arr Bs Tx Order p len Part.
assert(Top:forall q,Yo b q ->q=h).
{ intros q H;change(Yo(Yl b)q)in H;rewrite Frame in H.
unfold Yo in H,Ptr;rewrite Keys in H by(cbn;tauto);rewrite Ptr in H;now injection H. }
destruct(proj1(Parts p len)Part)as[(Seg&Low)|Source].
- pose proof(YiPv arr Arr)as Cut.
destruct Live as(q&H&_&_&_&_&_&_&_&Ready).
pose proof(YIt en q item p len(YaQ en q item Ready)Seg)as(_&Wide&Fit).
assert(E:q=h)by(apply Top;change(Yo(Yl b)q);now rewrite Frame).
pose proof(Bands p len Seg)as Range.
split;[lia|split;[exact Wide|split]].
+intros top At;rewrite(Top top At),<-E;exact Fit.
+unfold YU;lia.
- pose proof(YhVo t h src _ Rows Ptr p len Source)as(Start&Wide&Fit).
destruct Source as(r&I&W&J).
pose proof(YIt t h r p len(proj1(Rows r I W))J).
pose proof(proj1(Both r I W)).
refine(conj Start(conj Wide(conj _ _))).
+intros top At;rewrite(Top top At);exact(Fit h Ptr).
+unfold YU;lia.
Qed.
End QW6.

Module QVZ.
Import Qaq Qpv Qvo Qxs.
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
Import QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv Qas Qad QJ Qac.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yihm(t en b:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)dir seed item ws:
YF2 item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
Yl b=Yl en ->YaC en ws item ->
YJT en dir ->Yps en dir tx ->w2n tx<=w2n packet ->
forall hp parts c k,YSW b hp dir 20 24 parts c k ->
forall p len,seed p len ->YU c k p len.
Proof.
intros(h&outer&src&top0&old&fresh&warm&Parts&_&_&Rows&_&_&_&_&Both)
Frame Live(top&ps&rs&zs&ix&Dir&_&_&Gap)
((bound&other&recs&zones&Catalog&Limit&_) &_)Low hp pieces c k Piece p len InSeed.
pose proof(f_equal(@memory 64 _)Frame:memory b=memory en)as Same.
destruct(proj1(Parts p len)InSeed)as[(Seg&_)|(r&I&W&J)].
- refine(Gap ws item Live c k(or_introl _)p len Seg).
refine(Ywn en b top hp dir ps pieces rs zs Dir _ c k(or_introl Piece)).
intros;now rewrite Same.
- assert(Read:Yeo en bound dir other recs zones c k).
{ refine(Ywn en b bound hp dir other pieces recs zones Catalog _ c k(or_introl Piece)).
intros;now rewrite Same. }
pose proof(Limit c k Read);pose proof(proj1(Both r I W)).
pose proof(YIt t h r p len(proj1(Rows r I W))J).
left;lia.
Qed.

Lemma Yihn(s:S)hp dir registry R X(seed:word 64->N->Prop):
Yjg s hp dir registry R X ->
(forall parts c k,YSW s hp dir 20 24 parts c k ->
forall p len,seed p len ->YU c k p len) ->
Yjg s hp dir registry R(fun p len=>X p len \/seed p len).
Proof.
intros(Name&Low&A)Clear.
destruct(YJO _ _ _ _ _ A)as(ks&ns&ord&half&AT).
refine(conj Name(conj Low(Y2g _ _ _ _ _ ks ns ord half _))).
refine(Y8N s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl
(fun _ _ _ _ _=>eq_refl)_(fun _ V=>V)).
apply Y8i;intros p len Own c k Seg.
pose proof(YVx s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
destruct Own as[Private|[[Old|New]|Member]].
- exact(YI4 _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
- exact(YI4 _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_introl Old))).
- exact(Clear _ c k Piece p len New).
- exact(YI4 _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.

Lemma Yiho(s origin:S)hp registry R packet X seed:
Yfd X origin s hp registry R packet ->
YeNB seed hp registry R ->
Yfd(fun p len=>X p len \/seed p len)s s hp registry R packet.
Proof.
intros((Group&Old&_) &Regions)New.
refine(conj(conj Group(conj _(fun _ _ _ _ _=>eq_refl)))Regions).
intros p len[O|Nw];[exact(Old p len O)|exact(New p len Nw)].
Qed.

Lemma Yihp(s:S)bs tx buf arr msg owns X(seed:word 64->N->Prop):
Ydm s bs tx buf arr msg owns X ->
Ydm s bs tx buf arr msg owns(fun p len=>X p len \/seed p len).
Proof.
intros((K&Mark) &B&L&I&Look).
refine(conj(conj(or_introl K)_) (conj(or_introl B)(conj(or_introl L)(conj _ _)))).
- intros h r H R A p len P;left;exact(Mark h r H R A p len P).
- intros h r H R A p len P;left;exact(I h r H R A p len P).
- intros h old fresh warm H Bl Tx Msg G a C.
destruct(Look h old fresh warm H Bl Tx Msg G a C)as(p&len&Part&At).
exists p,len;exact(conj(or_introl Part)At).
Qed.
End QVZ.

Module QYH.
Import Qaq Qpv Qvo Qxs.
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

 
Theorem Yihq(t en b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:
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
forall p len,seed p len ->
(forall c k,regions c k ->YU p len c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->YU p len c k) /\YU p len ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
exists Y,(forall p k,seed p k ->Y p k) /\
YsF(YdG(Ydz arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydm b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work
(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&
(Heat& (origin&registry&regions&Group&Accounts&Private&Away) &Named) &IX).
pose proof(YhWu b bs tx msg fence first owns tx Runtime Name(N.le_refl _))as ReadBound.
exists(fun p len=>X p len \/seed p len).
refine(conj(fun _ _ H0=>or_intror H0) (conj _(Yihp b bs tx buf arr msg owns X seed Work))).
refine(conj _(conj Span(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists b,registry,regions;refine(conj(Yiho b origin hp registry regions packet X seed Group _) (conj _ Private)).
- intros p len Part.
destruct(Yihl t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low&Width&Bound&_).
exact(conj Low(conj Width(conj(Bound hp A)(Away p len Part)))).
- exact(Yihn b hp dir registry regions X seed Accounts
(Yihm t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws
Seed Frame Live Cache Limits Order hp)).
Qed.
End QYH.

Module QYI.
Import Base.
Import words.
Import panSem.
Import QM9 Qb7h Qbz QaR QY Qas Qbt Qb9 Qcj Qbs QaQ QaW Qaz Qbb Qaq Qad QaH Qbd Qee QCn QBh Qb7Z Q8l QEJ Qjz.
Open Scope N_scope.

Import finite_map.
Import QaI QSA Qy6 QO3 QbR QzK Qa5 QNG Qb7g.

 
Lemma Yihr {F}(s:state 64 F)bs tx msg fence first owns buf arr:
Y7 s bs tx msg fence first owns ->
Yj8 s bs tx buf arr ->YBc s ->
Ysh s bs/\
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b len,YZ ix b len ->YU b len buf 64.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_)Prot Pair.
assert(R:forall r,List.In r(old++fresh) ->Ybe s top r).
{ intros r J;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl J)))). }
split.
- split;[exact Pair|].
intros hp ix row P Name Si Ready Eq.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
destruct(Ybl s bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&ListEq& (_&Field) &_).
change(Yj s bs 72=Word(Yx q))in Field.
change(Yx row=theWord(Yj s bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(Member:List.In q(old++fresh))by(apply in_or_app;left;rewrite ListEq;apply in_elt).
assert(row=q)by(exact(Ya7 s top top row q(YaQ s top row Ready)(R q Member)Eq)).
subst row;intros b len c k B C.
exact(proj1(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))b len c k
(or_intror(or_intror(ex_intro _ q(conj Member B))))C).
- intros hp ix P Name Si b len Seg.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
destruct(proj2(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si))buf 64 b len(conj eq_refl eq_refl)Seg);[now right|now left].
Qed.

 
Theorem Yihs {F}(prior s:state 64 F)bs tx msg fence first owns buf arr dir(keep:word 64->N->Prop):
Y7 s bs tx msg fence first owns ->
Yj8 s bs tx buf arr ->YBc s ->
Yro prior s ->
(forall h,Yo prior h ->w2n h<=w2n tx) ->
(forall h ix,Yo prior h ->FLOOKUP(globals prior)(Yag true)=Some(ValWord(Yx ix)) ->
YaB prior h ix ->w2n dir<=w2n(Yx ix) /\
Yav(fun p k=>keep p k/\w2n p<w2n h)ix) ->
Yxj s dir buf tx keep/\Ysh s bs.
Proof.
intros Rt Prot Pair Origin Limit Old.
destruct(Yihr s bs tx msg fence first owns buf arr Rt Prot Pair)as(Sep&Buf).
split;[|exact Sep].
intros hp ix H N I b len Seg.
destruct(Origin hp ix H N I)as(h&P&G&R).
destruct(Old h ix P G R)as(Low&Away).
pose proof(YtS prior h ix b len(YaQ prior h ix R)Seg).
destruct R as(Base&Width&Wide&Live).
pose proof(Yha _ _ _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Limit h P).
unfold YiPC;split;[lia|split;[lia|split;[exact(Buf hp ix H N I b len Seg)|]]].
intros p k K;destruct(N.lt_ge_cases(w2n p)(w2n h))as[Earlier|Later];[|left;lia].
destruct(Away p k b len(conj K Earlier)Seg);[now right|now left].
Qed.
End QYI.

Module QPE.
Import Qaq Qpv Qvo Qxs.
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

 
Definition Ymw(tx:word 64)prev(p:word 64)len:=
88<=w2n p/\16<=len/\w2n p+len<=w2n tx/\
forall c k,YZ prev c k ->YU p len c k.

Lemma Yiht(t en:S)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)seed item prev:
YF2 item seed(w2n packet+96)t en bs pl rows n bo arr tx log buf msg fence first ->
YpA tx prev item ->
forall p len,seed p len ->forall c k,Ymw tx prev c k ->YU p len c k.
Proof.
intros(h&outer&src&hp&old&fresh&warm&Parts&Ptr&_&Rows&_&Floor&_)
Step p len Part c k(L&W&End&Clear).
destruct(proj1(Parts p len)Part)as[(Seg&_)|(r&I&Width&Seg)].
- destruct(Step c k L W End Clear p len Seg);[now right|now left].
- pose proof(YIt t h r p len(proj1(Rows r I Width))Seg).
specialize(Floor r I);right;lia.
Qed.

Theorem Yihu(sys t en b:S)prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:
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
(forall c k,regions c k ->(c=packet/\ k=96) \/Ymw tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->Ymw tx prev c k) /\Ymw tx prev ad 24) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
exists Y,(forall p k,seed p k ->Y p k) /\
YsF(YdG(Ydz arr)item)b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y/\
Ydm b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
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
refine(Yihq t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&
(Heat& (origin&registry&regions&Group&Accounts&Private&Earlier&Slots) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
pose proof(Yiht t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part)as Clear.
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|Pre];[|exact(Clear c k Pre)].
destruct(Yihl t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_&_&_&_&Apart&_).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs&RecordRange).
split;[intros c k Z;exact(Clear c k(Segs c k Z))|exact(Clear ad 24 RecordRange)].
Qed.
End QPE.

Module QQR.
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
Import Qpf Qpv QPE QpL Qaq Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

 
Theorem Yihv(s origin:S)hp registry regions out X ws bs pl msg prev(tx arr:word 64):
Yfd X origin s hp registry regions out ->
Yg3 s ws bs pl msg X prev ->
X(n2w 88)(w2n arr+128-88) ->w2n bs<=w2n arr ->w2n hp<=w2n tx ->
(forall c k,regions c k ->Ymw tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,YZ r c k ->Ymw tx prev c k) /\Ymw tx prev ad 24.
Proof.
intros(((Group&_) &Sep&_) &Bound&_) (_&_&_&_&_&_&Loc&High)Front Ord Hp.
assert(Clear:forall c k,88<=w2n c ->24<=k ->w2n c+k<=w2n hp ->
(forall p len,X p len ->YU p len c k) ->Ymw tx prev c k).
{ intros c k L Wide End Apart.
unfold Ymw;split;[exact L|split;[lia|split;[lia|]]].
intros p len Part;destruct(Loc p len Part)as[(_&E)|After].
- specialize(Apart _ _ Front);unfold YU in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart;right;lia.
- destruct(Apart p len(High p len(conj Part After)));[now right|now left]. }
split.
- intros c k Z;destruct(Bound c k Z)as(L&W&End).
refine(Clear c k L W End _);intros p len Part.
destruct(Sep p len Part)as(_&_&_&A&_);exact(A c k Z).
- intros ad r Member.
destruct(Group ad r Member)as(_&_& (_& (Live&_) &_) &_&Low&Limit).
split.
+intros c k Seg.
destruct(YIt s hp r c k Live Seg)as(Start&Width&End).
pose proof(proj1 Live)as Base.
refine(Clear c k ltac:(unfold sourceBase in Base;lia)Width End _).
intros p len Part;destruct(Sep p len Part)as(_&_&_&_&Rows).
exact(proj1(Rows ad r Member)c k Seg).
+refine(Clear ad 24 Low(N.le_refl _)Limit _).
intros p len Part;destruct(Sep p len Part)as(_&_&_&_&Rows).
exact(proj2(Rows ad r Member)).
Qed.
End QQR.

Module Q9k.
Import QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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

Import QaA QcM Qpf Qw7 QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qaq Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QfP QsX Qco QbO QEJ Qad Qee Qd0 QFm.
Open Scope N_scope.

 
Local Opaque Yi guestAst evaluate.
Theorem Yihw input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF(YdG(Ydz arr)item)u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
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
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
Yfd oldX prior last hp0 registry oldRegions oldPacket/\
Yg3 last oldWS bs oldPl oldMsg oldX prev/\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx/\
forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\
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
exists seed,YF2 item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first/\
exists mid,reached YbN b Yb3 mid/\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
Yj mid bs 32=Yj b bs 32/\account_snapshot b mid bs tx/\
Yg3 mid ws bs pl(Ydz arr) (YdG(Ydz arr)item)item/\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydm mid bs tx buf arr msg owns X/\
exists hp0 outer sources hp old fresh warm,
Yo tailfin hp0/\Yix tailfin tx hp0 outer sources/\
Yic tailfin hp0 sources(YdB sources) /\
(forall w q,YaC en w q ->Yav(YdB sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
Ygl tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall row,List.In row sources ->Yau row=32 ->
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yix mid tx hp0 outer sources/\
((forall row,List.In row sources ->Yau row=32 ->w2n packet+96<=w2n(Yx row)) /\
exists last rv,evaluate(Yb3,mid)=(Some(panSem.Return rv),last) /\
Yl final=Yl last/\clock final=clock last/\
(YcG b bs ->YcG last bs) /\
Yod b bs bo arr tx buf lo last/\
(forall a,YB tx 72 a ->memory last a=memory b a) /\
(YqQ mid last bs tx sources/\mark_step mid last bs tx) /\
YkE mid last tx/\
(exists Z,YkA last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\
Ydm last bs tx buf arr msg owns Z/\Yic last hp0 sources Z/\
YlL last bs bo buf(YdB sources) /\
Y3W(Ydz arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\

exists next,Yg3 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YU p k packet 96)next).
Proof.
intros owns Reg D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(YigQ item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
exists seed;split;[exact Seed|].
refine(Yihk input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
refine(Yihu sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)Order ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace _).
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&E&F1&G&H&J&K&M&N1&O&Q&R&T&V&W&
(Heat& (origin&registry&regions&Group&Accounts&Private&last&prior&hp0&oldRegions&oldPacket&oldX&oldWS&oldMsg&oldPl&PrevGroup&Data&Front&Hp&Sub) &Named) &IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ Named))IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
destruct(Yihv last prior hp0 registry oldRegions oldPacket oldX oldWS bs oldPl oldMsg prev tx arr PrevGroup Data Front Order Hp)as(Earlier&Slots).
split;[|exact Slots].
intros c k Z;destruct(Sub c k Z)as[Packet|OldRegion];[now left|right;exact(Earlier c k OldRegion)].
Qed.
End Q9k.

Module Q43.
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
Import asm.
Import Parameters.
Import QaA Qfn Qbd Qar QA0 QY QT QNG QbG QFX QtN Qbo9 Qc8d QOA Qvw Qbb Qb9 QAB QBh QeH Qjz QaI QaR QN QR8 Qas Qaz Qvo Qy6 QtW Qb8s QsX Qad Qee Qcj.
Open Scope N_scope.
Import QT8 QcTk QcTm QUz QOA QaQ Qaq QY Qas Qb8s Qvw QaI QtW Qc4x QtN Qcj Qb9 Qkj QGv Qw7 Qc8d QQ QG QJ QvW Qee Qac Qa5 QN QT QcTn Qb8A.

Import HostMemory.
Import Q3m Qy4 QxF Qc3r QKw QZ QHo Qcak Qpf QI1 Qcaj.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem Yihx(initial b mid last final:S)ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X lo:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n tx<=w2n packet ->
YbY b tx ->
FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
Yl final=Yl last ->
Yod b bs bo arr tx buf lo last ->
(forall a,YB tx 72 a ->memory last a=memory b a) ->
Yix mid tx hp0 outer sources ->
YkE mid last tx ->
YqQ mid last bs tx sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) ->
YkA last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm last bs tx buf arr msg owns X ->
Yic last hp0 sources X ->
YlL last bs bo buf(YdB sources) ->
Y3W(Ydz arr)mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
exists next,Yg3 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YU p k packet 96)next/\
YigV mid ws bs pl(Ydz arr)tx next/\
forall(s z prev:S)ret h0 previous prior oldTx oldOwn,
Yl s=Yl final ->
reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhz prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
YtA prev h0 bs tx previous prior ->
Yj s bs 32=Yj prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yx br) ->
Yb8(YZ br)prev s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB prev h0 q ->
YzM prev bs(Yx q) ->
Yb8(YZ q)prev s) ->
(forall q,List.In q prior ->YaB prev h0 q ->
Yav(YdG(Ydz arr)next)q) ->
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->
forall b k,YZ r b k ->YiQ5 h0 previous oldOwn b k) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(Ydz arr)next c k ->R c k) /\
Yb8 R s z/\Yl w=Yl z/\Yhz w h R bs tx arr finalRows peers.
Proof.
intros owns M Order Front Small Before Fit K L T Packet Fields Name Exit(_&Rows&_)Tx Directory Snap St Floor Pair Loop Work R Peers
(Min&w&item&W&Data& (Band&FromMid) &High).
rewrite Name in W;injection W as<-.
exists item;split.
- pose proof(YOL last final ws bs pl(Ydz arr)X item Min Exit Data)as Post.
refine(YigU final ws bs(n2w 88) (Ydz arr)item buf tx packet Packet _).
destruct Post as(Start&Place&Slot&Width&Header&Ready&Loc&_).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact FromMid|].
intros s z prev ret h0 previous prior oldTx oldOwn En At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks Run.
pose proof(eq_trans En Exit)as E.
pose proof(Y5k last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as Post.
pose proof(proj1(proj1 Post))as(hp&os&fs&warm&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:YbY s tx).
{ apply(YhD b s tx Fields).
intros spec I;pose proof(YCe spec I).
transitivity(Yj last tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
destruct High as(Apart&Runtime&_).
refine(YiQ7 initial mid s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X item prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks
(YLQ mid s tx hp0 outer sources Directory(YDj mid last s tx E Snap)Ts)
(proj1 Post)(Yzm last s bs tx buf arr msg owns X E Work)
(Yhd0 mid last s bs tx sources E St)(YVE last s bs bo buf _ E Peers)
Order Front Small Before Fit OB OT K L T(YpE last s bs _ E Rows)FieldsE
(YSt last s hp0 sources X E R)Floor Pair
(YuN last s bs tx msg fence first _ E Runtime)_ Run).
intros r I Width p k c len Hi Seg.
destruct(proj1(Apart p k Hi)c len(or_introl(ex_intro _ r(conj I(conj Width Seg)))))as[A|B];[now right|now left].
Qed.
End Q43.

Module Q9p.
Import QDJ QBg QDA QAB QhV.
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

Import QaA QcM Qpf Qw7 QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qaq Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QfP QsX Qco QbO QEJ Qad Qee Qd0 QFm Q9k Q43 QT8 QUz Q3m Qir Qah Qaf Qaa Qaj QQ Qbb QY Qvw Qkj QaQ Qbd.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yihy input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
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
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
Yfd oldX prior last hp0 registry oldRegions oldPacket/\
Yg3 last oldWS bs oldPl oldMsg oldX prev/\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx/\
forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbN,b)=(None,final) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo en ->
FLOOKUP(globals sys)YbA=Some(ValWord buf) ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgS pl bo a ->YfM owns lo bs arr buf a) ->
exists next,Yg3 final ws bs(n2w 88) (Ydz arr)
(fun p k=>YU p k packet 96)next/\
(forall p k,YdG(Ydz arr)next p k ->w2n p<w2n tx ->
YZ item p k) /\
(exists mid sources,reached YbN b Yb3 mid/\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
Yj mid bs 32=Yj b bs 32/\YiP5 b mid bs/\
YqQ mid final bs tx sources/\mark_step b final bs tx) /\
forall(s z priorState:state 64 HostMemory.HostMemory)ret h0 previous prior oldTx oldOwn,
Yl s=Yl final ->
reached Ybo en(Yh guestFn_merge_tx_into_block)s ->
Yhz priorState h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
YtA priorState h0 bs tx previous prior ->
Yj s bs 32=Yj priorState bs 32 ->
memaddrs s=memaddrs priorState ->be s=be priorState ->
(forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yx br) ->
Yb8(YZ br)priorState s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB priorState h0 q ->
YzM priorState bs(Yx q) ->
Yb8(YZ q)priorState s) ->
(forall q,List.In q prior ->YaB priorState h0 q ->
Yav(YdG(Ydz arr)next)q) ->
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->
forall b k,YZ r b k ->YiQ5 h0 previous oldOwn b k) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdG(Ydz arr)next c k ->R c k) /\
Yb8 R s z/\Yl w=Yl z/\Yhz w h R bs tx arr finalRows peers.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(Yihw input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
RootSys ToEn Key Time InputOrder Sponge DirFloor Words)
as(seed&_&mid&Site&Transport&SlotMid&StableB&MidData&X&_&_&_&hp0&outer&sources&hp&old&fresh&warm&_&_&_&_&Floor&Apart&_&_&
Directory&_&last&rv&_&Exit&_&_&Carry&Tx& (St&MarkStep) &Snap& (Z&Loop&WorkZ&RowZ&Peers&Payload) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ RootSys ToEn)as At.
assert(W:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YbN b _ _
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Build))eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_).
pose proof(proj1 Ord)as BsKey.
change(w2n YG)with 2701132496 in Sponge.
destruct(Yihx start b mid last final ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources Z lo
M ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
Name W Exit Carry Tx Directory Snap St Floor Apart Loop WorkZ RowZ Peers Payload)as(next&Data&FromMid&Finish).
exists next;split;[exact Data|split].
{ intros p k High Early;exact(proj1(FromMid item MidData p k High Early)). }
split.
{ exists mid,sources;split;[exact Site|split;[exact Transport|split;[exact SlotMid|split;[exact(proj1 StableB)|]]]];split.
- exact(Yhd0 mid last final bs tx sources Exit St).
- exact(YEP b mid final bs tx(proj2 StableB)(YEP mid last final bs tx MarkStep(YLB last final bs tx Exit))). }
intros s z priorState ret h0 previous prior oldTx oldOwn E Path.
exact(Finish s z priorState ret h0 previous prior oldTx oldOwn E(Yn _ _ _ _ _ _ At Path)).
Qed.
End Q9p.

Module QMh.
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

Definition history_cache_origin(sys:S) (tx arr:word 64)next:=
forall w prev,YaC sys w prev ->
exists item,YpA tx prev item/\
forall b k,YdG(Ydz arr)next b k ->w2n b<w2n tx ->
YZ item b k.

Definition Yihz(s:S)bs tx arr next:=
exists(priorState:S)h0 previous prior oldTx oldOwn,
Yhz priorState h0 oldOwn bs oldTx arr previous prior/\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\w2n h0<=w2n tx/\
YtA priorState h0 bs tx previous prior/\
Yj s bs 32=Yj priorState bs 32/\
memaddrs s=memaddrs priorState/\be s=be priorState/\
(forall br,List.In br previous ->Yj priorState bs 32=panSem.Word(Yx br) ->
Yb8(YZ br)priorState s) /\
(forall q,List.In q prior ->Yau q=32 ->YaB priorState h0 q ->
YzM priorState bs(Yx q) ->
Yb8(YZ q)priorState s) /\
(forall q,List.In q prior ->YaB priorState h0 q ->
Yav(YdG(Ydz arr)next)q) /\
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->
forall b k,YZ r b k ->YiQ5 h0 previous oldOwn b k).

Definition Yii0(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev(ceiling:word 64):=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists initialX,Yj8 b bs tx buf arr/\
Ybz b msg/\YBc b/\
Yro sys b/\
named_storage_index_covered b initialX/\
Ydm b bs tx buf arr msg owns initialX/\
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet/\Yjg b hp dir registry regions initialX/\
YkY registry regions records zones/\
exists(last:state 64 HostMemory.HostMemory)prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
Yfd oldX prior last hp0 registry oldRegions oldPacket/\
Yg3 last oldWS bs oldPl oldMsg oldX prev/\
oldX(n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n ceiling/\
forall c k,regions c k ->(c=packet/\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt b hp parts records zones ix).

Definition Yii1(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev:=
Yii0 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev tx.







Import Qv3 Qc8f QfJ Qbi QQb.

 
Definition Yii2(sys:S)bs(tx arr:word 64) (Post:table_instance ->Prop) :=
forall z h0 previous prior oldTx oldOwn,
Yhz z h0 oldOwn bs oldTx arr previous prior ->
w2n h0<=w2n tx ->(Yhbe z bs arr/\Yigx z sys bs h0/\YtA z h0 bs tx previous prior) ->
Yj sys bs 32=Yj z bs 32 ->memaddrs sys=memaddrs z ->be sys=be z ->
(forall q,List.In q(previous++prior) ->YaB z h0 q ->Yb8(YZ q)z sys) ->
(forall q,List.In q prior ->Yau q=32 ->YaB z h0 q ->
YzM z bs(Yx q) ->target_clear sys bs tx arr q ->Post q).
End QMh.

Module Qxh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QLn QkP Qi4 QfY Qdg Qt4 Qvr Qj8 QaJ Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 QaL Qjo QaE Qcu QAt QJ Qkt QPH QN QAu Qat Qru QuP Qil Qjk.
Import Qrt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.


Import Qaa Qe4 Qiv Qb3 Qap QG.
Definition YwL {F}(Live:state 64 F->Prop)(s a b:state 64 F)lower:=
exists pre pc,let y:=YjJ(dec_clock pre)b pc in
QbB.driver_prefix s pre/\live_history Live s pre/\
Yao Yar pre=true/\evaluate(YV,dec_clock pre)=(None,y) /\
Yao Yar y=true/\lower<clock y/\
a=Ybm(Ya5(dec_clock pre))pc/\
eval(dec_clock pre)(Yba(strlit "ev")0)=Some pc/\
forall j,~YbS(dec_clock pre)y j.

Lemma Yii3(start head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8)byte precondition:
reached QG.entry_call start driver head ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->YbR start x) ->
dispatch_ready byte precondition start(lower+1) ->
YwL Live head a b lower ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->List.In(w2n op)Yfw ->evaluate(YA,a)=(None,b) ->
w2n op=byte ->forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec.
Proof.
intros Root Heads Ready(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Writer Body Byte ev rec Ex Fr Gap.
set(y:=YjJ(dec_clock x)b pc)in*.
destruct(YaN YI YV(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
refine(Ready head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)
N1 N2 _ NK Pc(Yn _ _ _ _ _ _ Root Site)Body eq_refl Fetch Byte ev rec Ex Fr Gap).
intros[I _];contradiction.
Qed.
End Qxh.

Module QcbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaX Qbe QbB Qa4 QaL Qcm QaE QJ Qac QN Qat Qi2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qiv Qdr.

 
Definition Yii4 {F}(Live:state 64 F->Prop)head bs tx lower:=
forall x y,live_history Live head x ->QbB.driver_prefix head x ->
Yao Yar x=true ->Live x ->
evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->Live y ->
account_snapshot x y bs tx.

Lemma Yen7 {F}(Live:state 64 F->Prop)head bs tx lower:
Yii4 Live head bs tx lower ->
forall x,live_history Live head x ->Yao Yar x=true ->lower<clock x ->
account_snapshot head x bs tx.
Proof.
intros Step x Hist;induction Hist as[|a b P IH Past On Run A B];intros Next Cut.
- exact(YdZ head head(Yc4 head)bs tx eq_refl(Yjj head bs tx)).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
exact(Yci head a b bs tx(IH On ltac:(lia))
(Step a b P Past On A Run Next Cut(B Next))).
Qed.
End QcbF.

Module QcbG.
Import Qxh QcUt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmq QcbF Qdr QcTe QcO Qas QaI Qbj QZ Qaq QY.

Import Qc4.

Definition Yii5 {F}(Live:state 64 F->Prop)head bs tx lower:=
forall x y,live_history Live head x ->QbB.driver_prefix head x ->
Yao Yar x=true ->Live x ->
evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->Live y ->
forall cost,YbS(dec_clock x)y cost ->account_snapshot x y bs tx.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition Yii6(s:state 64 F)lower:=
(Yii5 L s bs tx lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YwL L s a b(lower-1) ->YdD L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma Yii7(s:state 64 F)lower:
mapped s ->Yii6 s lower ->Yii4 L s bs tx lower.
Proof.
intros M(Finish&Other).
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya3(Yl y)ev rec);now rewrite E]]]]. }
intros pre y History Prefix On0 Before Iter Enabled Cut After.
destruct(YeQ pre On0)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)
(while_body_run _ _ _ w Guard NZ Cl))as At.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(YiTN driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)
as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- destruct(YaN YI Ybv mid)as(j&Cost).
refine(Finish pre(YcQ(dec_clock pre)fin(strlit "done"))
History Prefix On0 Before Iter Enabled Cut After(12+j)_).
exists mid,fin,j;exact(conj Select(conj Done(conj Frame(conj End(conj Cost(conj eq_refl(or_introl eq_refl))))))).
- set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf pre a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Origin:YdD L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(YdZ pre out(YjJ(dec_clock pre)out pc)bs tx eq_refl
(Yci pre a out bs tx
(YdZ pre pre a bs tx eq_refl(Yjj pre bs tx))_)).
destruct(classic(YeJ a op))as[Test|No].
2:{ assert(Edge:YwL L s a out(lower-1)).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj Enabled(conj(N.le_lt_trans _ _ _(N.le_sub_l lower 1)Cut)(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Site Fetch No Body Cut Edge Origin La(Lf(YjJ(dec_clock pre)out pc)out eq_refl After)). }
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&Limit&_&_&Bl&_&_&Gr&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFu a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Y25 a out bs tx hp os Dom Byte Bl _ _).
+intros i Bound;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros q I.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as Q.
split;[exact Q|];intros b k addr Seg Cell;apply W.
destruct Q as(Lo&_&Wide&Live).
pose proof(YcA a hp _ _ _ _ Live Lo Wide b k Seg).
unfold YB in Cell;lia.
Qed.
End Driver.
End QcbG.

Module QcbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qb6 Qar Qkv Qau Qet QaJ QaX Qbe Qb4 QbY QbM Qaj QcO QbB QQ QaL QbP QjZ Qai Qcz QJ Qfy Qjf Q0o QlZ Qk6 QcXa Qie Qia QyB QhH Qdr QeN Qaa QaR QN QG Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yii8 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybm(Ya5(dec_clock x))pc in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
reached QG.entry_call start YA a ->lower<=clock x ->Live x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
exists ev rec root stack tail l ws kb X stamp,
YaK x ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
xinv ev rec tail l a/\Yad x ev/\Y8 a/\
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) /\
Ydp stamp a bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start a U P At Past Site Time Lx Head Store.
pose proof(proj1(proj1 Head))as Bank.
destruct(proj1(proj2 Head))as(Full&Floor&Own&Order).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1(Yia start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(Yhg x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill))).
assert(Chain:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya1 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct(Yjt input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hb).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YmF input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)
as(_&ws&old&_&_&_&_&_&Cache&_).
assert(Init:Yi9 a bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ a((ev,rec)::tail))).
{ refine(YIT a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain ltac:(lia)Cache).
destruct(YAN x a bs tx msg fence first eq_refl Own)as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(Yyo x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
}
destruct(YXS bs pl rows n bo arr tx log buf msg fence first ws kb _ a Init)as(stamp&Pin).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit Time)as Arena.
exists ev,rec,root,stack,tail,l,ws,kb,(YnQ a((ev,rec)::tail)),stamp.
exact(conj C(conj Nest(conj Xa(conj Buf(conj Arena(conj Key Pin)))))).
Qed.

Lemma Yii9 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u op owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybm(Ya5(dec_clock x))pc in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
reached QG.entry_call start YA a ->lower<=clock x ->Live x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Y7 u bs tx msg fence first owns ->
Qdr.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Kind Rt.
destruct(Yii8 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev&rec&root&stack&tail&l&ws&kb&X&stamp&C&N&Inv&Buf&Arena&Key&Pin).
exact(proj2(YiZ2 stamp input ctxt s0 k lower x u u pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns
D U P Site Fetch Call Low Kind eq_refl Rt(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
Store C N Inv Buf Arena Key Pin)).
Qed.
End QcbH.

Module QcbI.
Import Qaa QcXm Qjj QcOP QlZ Qk0 Qb6 Q0o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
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
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QfY Qef QaJ Qc4 QaX Qbe Qb4 Qak QbB Qa4 QaL QbP Qjo Qai QaE Qcu QJ QcbH Qjf Qe4 QcXw Qmh Qie Qj1 QkC Qdr QaR QN QjM QG Qat Qd8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiiA input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)x pc u(op:word 8)owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybm(Ya5(dec_clock x))pc in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
reached QG.entry_call start YA a ->lower<=clock x ->Live x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
YBk start lower ->YAv start lower ->YmD start lower ->Yi4 head msg owns ->
Y7 x bs tx msg fence first owns ->
~YeJ a op ->List.In(w2n op)Yfw ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
let y:=YjJ(dec_clock x)u pc in
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<=clock y ->(forall j,~YbS(dec_clock x)y j) ->
((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245)) ->Y7 u bs tx msg fence first owns ->
Qdr.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Selected Cr WarmHead Query Tx No Writer Pc y On Run Next Cut NC Kind Rt.
destruct(Yii8 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev&rec&root&stack&tail&l&ws&kb&X&stamp&C&N&Inv&Buf&Arena&Key&Pin).
destruct(YaN YI YV(dec_clock x))as(j&W).
pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Tx
(Yt8 head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
destruct Kind as[IsPaid|CreateByte].
2:{ pose proof(YiDF input ctxt s0 k lower D U P WarmHead Cr head x y j At Past On Run Next Cut
(proj1(proj1 Head))W pc u op AS(NC j)N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch CreateByte Arena ev rec
(proj1 Inv)Fr Gap(Yen x a ev eq_refl Buf))as Ready.
destruct(proj1(proj2 Head))as(Full&Floor&Own&Order).
pose proof(proj1(Yia start x bs tx msg fence first Full Floor Own))as Res.
destruct(proj2 Res ev rec tail C)as(extra&Rextra&Ch).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YiZV stamp input ctxt s0 k lower x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call Low CreateByte Tx(proj2(proj2(proj2 Head))Past Lx a eq_refl)
Store C N Inv Buf Arena Key(YfT bs tx msg fence first x a ev eq_refl Target)
(ex_intro _ extra(conj(Ya1 x a bs tx msg fence first eq_refl extra Rextra)Ch))_ Pin)).
intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(Yn _ _ _ _ _ _ Site Hit)Eq))). }
destruct(Selected head x y j At Past On Run Next Cut(proj1(proj1 Head))W pc u op AS(NC j)N1 N2
(fun B=>Skip(proj1 B))NK Pc Site Call eq_refl Fetch IsPaid ev rec(proj1 Inv)Fr Gap)
as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(YiZi stamp input ctxt s0 k lower x u u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia)IsPaid eq_refl Rt
(proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl)
Store C N Inv Buf Arena Key(YfT bs tx msg fence first x a ev eq_refl Target)_ Pin)).
intros h AtH En pre Prefix Tpre.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yen x a ev eq_refl Buf)Arena h pre AtH En Prefix Tpre))).
Qed.
End QcbI.

Module Qv4.
Import Qc4 QaE Qat.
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
Import QTS QbUq QbUr QbUv Qb4I QbUp QpV QiF Qar QhB Qd1 Qah QU QrX QaJ QaX Qbe Qb4 QayU QwN QEe QaC QbB Qd5 Qa4 QQ QaL Qab Qcu QJ Qac QcUu Qiv QxL Qb5H Qaa QN QhQ QG Qaz Qby Qfg Qad QbDb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma YiiB(start s t:S):
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 64)) ->evaluate(YA,s)=(None,t) ->
Ycj s ->P s ->P t.
Proof.
intros Before After M0 Site Fetch Call(ev&rec&Fr&Lo&Gap&Stack)LiveS.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&_&_&_&_&Group&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgLO start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(St&G&Mem).
pose proof(YRC s t _ M Fetch YgLQ Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YOB bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply Mem;[exact B|lia]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
pose proof(YgLP s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
destruct(YgLS s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm
Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Lemma YiiC input ctxt s0 k(s t:S) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n pl<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached QG.entry_call start YA s ->Ykf op ->
eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->
YhA start pl ->Ycj s ->P s ->P t.
Proof.
intros D start PL Before After M Site Test Fetch Run Digit Stack(prior& (rn&L&Facts) &Bound).
destruct(YgLY input ctxt s0 k s t op pl D M Site Test Fetch Run Digit Stack)as(_&G&_&J&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Facts as(_&_&_&_& (hp&_&_&_&H&_&Max&_) &_).
change(w2n hp<=scratchStart)in Max.
assert(Keep:forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros h a Ptr Low High;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;apply W;lia. }
destruct(YgLN s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte(fun h a Ptr Low High _=>Keep h a Ptr Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Lemma YiiD input ctxt s0 k(s t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 92)) ->Ycj s ->
evaluate(YA,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->P s ->P t.
Proof.
intros D start M0 Site Fetch(ev&rec&Fr&Lo&Gap&Stack)Call Before After(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).

pose proof Facts as(_&_& (h0&o&rr&_&_&_& (_&_&_&_&_&_&Name&_) &_) &_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YJZ input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)YA s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&G&Mem).
pose proof(YRC s t _ M Fetch ltac:(vm_compute;reflexivity)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgLM bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YSv;lia|lia]. }
destruct(YgLN s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte ltac:(intros top x Ptr;pose proof(Yc0 s hp top H Ptr)as Eq;subst top;exact(W x))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Definition YiiE(op:word 8):Prop:=YHk(w2n op).

 
Context(head:S)(lower:N)(Live:S->Prop).
Definition YiiF(pending:word 8->Prop) :=
forall x y,live_history Live head x ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbS(dec_clock x)y j ->P y) /\
(forall pc u,let a:=Ybm(Ya5(dec_clock x))pc in
reached driver head YA a ->evaluate(YA,a)=(None,u) ->
Yl y=Yl u ->lower<clock u ->YiTP x y u pc ->P a -> ~Yevn a ->
forall op:word 8,eval a Yaq=Some(ValWord(w2w op)) ->
Ycj a -> ~YeJ a op ->pending op ->P u).

Theorem YiiG input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YhA start pl ->w2n pl<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YiiF YiiE ->
YiTQ head lower bs pl rows n bo arr tx log buf address msg fence first lo Live.
Proof.
intros D start M Visit Digit PL Before After Steps x y Past Site On Run Enabled Time Lx Ly Px.
destruct(Steps x y Past Site On Run Enabled Time Lx Ly Px)as(Child&Dispatch).
split;[exact Child|].
intros pc u a At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest.
pose proof(Yn _ _ _ _ _ _ Visit At)as Path.
destruct(classic(Ykf op))as[Test|Other].
- exact(YiiC input ctxt s0 k a u op D PL Before After M Path Test Fetch Call Digit Stack Pa).
- destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YiiB start a u Before After M Path Fetch Call Stack Pa).
+destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
*unfold w2w in Fetch;rewrite Load92 in Fetch.
exact(YiiD input ctxt s0 k a u D M Path Fetch Stack Call Before After Pa).
*exact(Dispatch pc u At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest
(YgCu a op Other NotHash Not92 Rest)).
Qed.
End Simple.
End Qv4.

Module Qwp.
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
Import Qb4I QbUx QbUp QpV Qi4 QfY Qar Qan Qbe QaC Qa4 QQ QaL Qab Qai QJ Qac Qv4 Qov Qjf Qiv QcVh Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Definition YiiH(op:word 8):Prop:=List.In(w2n op)Yfw.

 
Theorem YiiI input ctxt s0 k head lower(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ykb head lower Live ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,Live x ->Base x) ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiH ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiE.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(YiiH op))as[Writer|Reader].
{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest Writer). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymr a(w2n op)).
{ unfold Ymr.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YGa start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
destruct Pa as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&_&_&_&Ptr&_&Max&_) &_).
destruct(YiVb input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_&G&W).
pose proof(YRC a b(n2w(w2n op)) (path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))
Fetch(YgLb a _ Kind)E)as J.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
destruct(YgLN a b bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte ltac:(intros top x H Low High _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply W;lia)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
End Simple.
End Qwp.

Module QcbJ.
Import QcTe Qdr QZ QY Qaq Qkj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qe7 BBCopy Qb4I QpV QbS5 Qto QbS4 QbS7 Qb6 Qdg Qar Qau Qet Qan QnZ QcA QaJ Qbe QbY QbM QcO QaC Qa4 QQ QaL Qab QjZ Qai Qcz QJ Qac Qag QcZx Qwp Qv4 Qov Qjf Qiv QrS QlZ QZH Qie Qia QeN Qkm Qaa QN Qas QG Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Definition YiiJ(op:word 8):Prop:=
YiiH op/\ ~List.In(w2n op)YmX.

 
Lemma YiiK(start x a u:S)(op:word 8):
mapped start ->reached QG.entry_call start YA a ->
List.In(w2n op)YmX ->eval a Yaq=Some(ValWord(w2w op)) ->
Yl a=Yl x ->
YbR start x ->payment_packet start bs tx msg fence first x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
Y8 x ->Yd8 a ->w2n log+YJ<=w2n tx ->
evaluate(YA,a)=(None,u) ->P a ->P u/\Qdr.account_snapshot a u bs tx.
Proof.
intros M Site Hit Fetch Begin
(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_)
(Full&Floor&Own&Order)Store Arena Ready After Call Pa.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Yhg x a root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E1&R1&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(Yip x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yia start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y8 a)by(change(Y8(Yl a));rewrite Begin;exact Arena).

pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.
destruct(Yiel a bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))
as(addr&high&prior&Low&High&Second&Bound&Gap).
destruct Pa as(other&Live&_).
assert(addr=address).
{ pose proof Live as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.

destruct(Y9u a bs pl rows n bo arr tx log buf address msg fence first lo prior Second
(fun p J=>N.le_trans _ _ _ High(Bound p J)))as(items&Rows&Reg).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
assert(Clear:forall q,List.In q items ->Yav(YcI a ev)q).
{ intros q I b len c k0 Part Seg.
refine(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)
b len c k0(or_introl(conj R _))Seg).
exists ev,rec;exact(conj(or_introl eq_refl)Part). }
pose proof(Ysy x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as ReservedLog.
pose proof Xa as(_& (Act&_) &_&L88).
pose proof(YgEo a ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items
Act L88 ReservedLog Lay After Ext Clear)as Storage.
destruct(YuG a ev Ba Aa(Ready ev(proj1(proj1(proj1 Xa)))))as(H32&H64&Gas&Align&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(Y5v start a u root stack ev rec tail l(w2n op)_ _ hp _ Storage
M Site Range Fetch Ma Nest Xa Ba Aa(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof(YRC a u _ Ma Fetch(YgEZ _ Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
2:{ destruct Foot as(_&_&_&Keep&_).
pose proof Lay as(_&_&_&BT&_&_&_&_&_&_&Bl&_).
refine(Y25 a u bs tx hp old Dom Byte Bl _ _).
- intros i OffBound;unfold Yj;apply Keep;left;left;unfold YB.
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros q InOld.
assert(InAll:List.In q(items++(old++fresh)++warm)).
{ apply in_or_app;right;apply in_or_app;left;apply in_or_app;now left. }
split;[exact(proj1(proj1 Group q InAll))|].
intros bb len0 p Seg Cell;apply Keep;left;right;right;right;exists q,bb,len0;auto. }
destruct(YgEp a u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J Foot)as(next& (count&Result) &FloorNext).
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.
Theorem YiiL input ctxt s0 k head lower(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ykb head lower Live ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiJ ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiH.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(List.In(w2n op)YmX))as[InLog|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:Yl a=Yl pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as((Bank&_) &Packet&_).
pose proof(proj1(YGa start a pre(proj1 M)Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymq start pre Yca lower M(Yae guestAst _ s0 D)U Prior eq_refl
(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as Arena.
exact(proj1(YiiK start pre a b op M Site InLog Fetch Eq Bank Packet
(Chains pre History On ltac:(lia))Arena Copy After E Pa)).
Qed.
End Simple.
End QcbJ.

Module QcbK.
Import Qdr.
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
Import Qgd QpV Qef Qar Qkv Qb3 Qan QaJ Qbe QbY QaC Qa4 QaL QbP Qai QJ Qac Qfy QcbJ Qv4 Qjf Qiv QRv Qmh QcWL Qie Qia Qj1 QkC Qaa QaR QN QG Qct.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QcWx QQ.
Section Self.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma YiiM input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->
Yaw x ->Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->
P s ->P t/\Qdr.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Eq Sponge Before After Query Rt Cx
(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&_)Store Time Fetch Run
(prior& (rn&items&Facts) &Bound).
pose proof Facts as(_&_&_&_&R&_).
pose proof(Yce x s Eq Cx)as Links.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Eq(Store ev rec tail Chain))as Old.
assert(Entry:Yay s ev rec)by(change(Yay(Yl s)ev rec);now rewrite Eq).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as((_&Top) &ws&item&_&Work&_&_&Place&Cache&_).
pose proof(YvE s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfT bs tx msg fence first x s ev Eq Target)as T.

destruct(YiWo input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items
D U Prior Site Fetch Run Time Entry Fr Gap Ix T Sponge Before After Work
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Place Cache)as(((next& (count&Result) &Floor) &_) &Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.

Definition YiiN(op:word 8):Prop:=YiiJ op/\w2n op<>71/\w2n op<>93.

Theorem YiiO input ctxt s0 k head lower owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->Yi4 head msg owns ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\Yaw x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiN ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiJ.
Proof.
intros D start U Prior Root Front Before After M Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)71)as[SelfOp|Other].
2:{ destruct(N.eq_dec(w2n op)93)as[Transient|Remain].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases(conj Other Remain))). }
unfold w2w in Fetch;rewrite Transient in Fetch.
destruct Stack as(ev&rec&Fr&Small&Gap&St).
destruct Pa as(prior& (rn&items&Facts) &Bound).
destruct(proj1(YiXl input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first first(n2w 0)address lo items D M(Yn _ _ _ _ _ _ Root At)After Fr Gap Small St
(Yce pre a eq_refl(proj2(Tables pre Lx)))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Fetch E))as(next& (count&Result) &Floor).
exists next;split;[exists count,items;exact Result|exact Floor]. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
destruct(Tables pre Lx)as(Rt&Links).
unfold w2w in Fetch;rewrite SelfOp in Fetch.
exact(proj1(YiiM input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query Rt Links
(Heads pre History On ltac:(lia))(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Self.
End QcbK.

Module Qwq.
Import Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import BBCopy QpV Qb6 Qar Qkv Qet Qan QaJ Qbe QbY QaF QbM Qaj QaC QbB Qa4 QQ QaL Qkz Qai QJ Qac Qag QcVw Qfy QcbK Qv4 Qov Qjf Qiv QlZ Qie Qia QxL QeN Qkm Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Simple.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Definition YiiP(op:N):Prop:=((op=49 \/op=63 \/op=59) \/op=60).

Lemma YiiQ input ctxt s0 k lower(head x a t:S)op(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->Yl a=Yl x ->
YiiP op ->(op=60 ->Yd8 a) ->w2n YG<=w2n bs ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbB.driver_prefix head x ->Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,t) ->
P a ->P t/\(Qdr.account_snapshot a t bs tx).
Proof.
intros D start U Prior Site Begin Kind Ready Sponge
(((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) &_) &
(Full&Floor&Own&Order0) &_&JournalAt)Visit Lx Store Time Fetch Run
(prior& (rn&items&Facts) &Bound).
destruct(JournalAt Visit Lx a Begin)as(_&_&_&After& (e&rr0&aa&ak&_&_&_&L) &Core&_&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Yhg x a root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
destruct(Yia start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))as Old.

destruct(Yjt input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YmF input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order&ws&item&_&Work&_&_&Place&Cache&_).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 Xa)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy4 input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as GapKey.

destruct(YiWE input ctxt s0 k a t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items
D Kind Ready Ba Site U Prior Sponge Order Nest Xa R Handles(proj2 L)Fetch Run Time GapKey After Work
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) (conj Place Cache))as(((next& (count&Result) &FloorNext) &_) &Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.

Definition YiiR(op:word 8):Prop:=YiiN op/\ ~YiiP(w2n op).

Theorem YiiS input ctxt s0 k head lower(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ykb head lower Live ->
mapped start ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiR ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiN.
Proof.
intros D start U Prior Root Front Before After Fuel M Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(YiiP(w2n op)))as[Kind|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
assert(Copy:w2n op=60 ->Yd8 a).
{ intro Need;exact(proj1(YGa start a pre(proj1 M)Site eq_refl
(Fuel pre Prefix On ltac:(lia)History a op eq_refl At Fetch(or_intror(or_introl Need))))). }
exact(proj1(YiiQ input ctxt s0 k lower head pre a b(w2n op)Live D U Prior Site eq_refl Kind Copy Front
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End Simple.
End Qwq.

Module QcbL.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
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
Import QpV QfJ Qef Qar Qkv Qet QAZ Qan QaJ Qbe QbY QaF QbM Qaj QaC QbB Qa4 QQ QaL QbP Qai QJ Qac Qag Qfy Qwq QcZx Qv4 Qjf Qiv QcWG QZH Qmh Qie QpL Qia Qj1 QkC QxL Qaa QaR QN Qas QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section LoadRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma YiiT input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->

Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbB.driver_prefix head x ->Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->
P s ->P t/\Qdr.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) &
(Full&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &_&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order&ws&item&WS&Work&Floor&_&Place&Cache&_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfT bs tx msg fence first x s ev Begin Target)as T.
destruct(Yiel s bs pl rows n bo arr tx log buf msg fence first _ lo Old(ex_intro _ address Pa))
as(addr&high&prior&Low0&High&Second&Bound&Apart).
destruct Pa as(other&Was&_).
assert(addr=address).
{ pose proof Was as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.

destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first high prior Second Bound)as(inner&Prev&Reg).
pose proof Old as((w&i&Gaps&_&OldCache&_) &Loc&_).
pose proof(proj1 Cache)as Curr.
destruct(live_cache_unique s ws item w i Curr OldCache)as(-> & ->).
pose proof Prev as(_& (_&_&_&_&_& (h&os&fs&hot&Lay) &_&Ext&_) &_).
assert(Inner:forall r,List.In r inner ->Yav(YZ item)r).
{ intros r I b len c size Part Seg.
pose proof(proj1(YCA s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first inner r Ext I h os fs hot Lay))as Rq.
destruct(N.lt_ge_cases high(w2n b+len))as[Large|Small].
- exact(Apart h r(proj1 Lay)Rq(Reg r I)b len c size
(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Curr Part)))))Seg).
- left;pose proof(Bound _(Reg r I))as Min.
pose proof(proj1(YIt s h r c size Rq Seg));lia. }
destruct(YiWh input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
ws item kb first(n2w 0)address high inner D Site Fetch Run X Fr Gap(proj2 L)U Prior Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After
(conj Place Cache)Prev Gaps(Loc ws item Curr)Inner)as(Snap& (next& (rn&Data) &Fl) &_).
split;[|exact Snap].
exists next;split;[exists rn,inner;exact Data|intros q J;exact(N.le_trans _ _ _ High(Fl q J))].
Qed.

Definition YiiU(op:word 8):Prop:=YiiR op/\w2n op<>84.

Theorem YiiV input ctxt s0 k head lower owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiU ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiR.
Proof.
intros D start U Prior Root Front Before After Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)84)as[LoadOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj1(YiiT input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Pa)).
Qed.
End LoadRows.
End QcbL.

Module QcbM.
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
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag QLZ QbX Qrg QhB Qkn QaM Qce Qah Qay Qh0 Qa0 QbL Qbf Qd1 QaD Qpk Qb5H Qb5I QmT QIC Qcu QIe Qb5G QwA Qb53 Qa2 Qae QU.
Import panSem.
Import Qax QcG Qcs Ql3 QbN Qft QfO Qao QaS QJ Qaf QN QT Qdn.
Import lemmas.
Import QamL Qan2 Qao5 Qan1 QanK QdZ Qci QqL Qa86 QdI Qm6 Qab Qo0 QQ Qdy QbN Qla QG Qlm Qcv Qbu QaM QcY Qdx QcG Qor Qao QiY Qax Qav Qcs QbJ Qae QN QT QJ Qaf.
Import list.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Ql3 Qax Qcs Qan2 QHd.

 
Definition YiiW(p:prog 64):bool:=QHd.invokes_name(strlit "set_storage")p.

Local Example driver_storage_heap_checks:
YjS[]driver=true/\YhI driver=true/\
excludes_site YlQ Yl2 driver=true/\
List.forallb(YaG YiiW writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem YiiX {F}(en s:state 64 F)floor p:
code en=Yi ->YaJ floor(globals en) ->
reached driver en p s ->YiiW p=true ->
YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct driver_storage_heap_checks as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached driver en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Ym9 driver en floor Code NoReset YiiW
Table Marks Pure Alloc p s Site Observer).
Qed.
End QcbM.

Module Qwv.
Import Qdr QQ2 QaA.
Import QcbL Qv4 Qxh Qiv FirstDirectRows Qe4 Qa4 Qbe Qac QcUu Qjo.
Import Qao Qa2 Qad QcbM Qaa.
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
Import QpV Qef Qb6 Qar QcbM Qb3 Qet Qan QnZ QaJ Qap QbY QaF QbM Qaj QaC QbB QQ QaL QbP Qai QqG QJ Qac Qag Qjf QlZ Qmh Qie Qia QcWt Qj1 QkC QxL QaS QaI QaR QN QG Qru.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section StoreRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma YiiY input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->

Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbB.driver_prefix head x ->Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
code head=Yi ->YaJ lo(globals head) ->
reached driver head YA s ->
(forall p r,Yay s p r ->YH p ->w2n r+104<=w2n p ->YwT lower s p r) ->
Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
P s ->P t/\Qdr.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) &
(Full&Stack&Owned&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Code Alloc At Cells EndTables Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &_&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfT bs tx msg fence first x s ev Begin Target)as T.

pose proof(proj1(Yia start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yko x s bs tx msg fence first _(f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
refine(proj1(YiXe input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak address lo
D Site Fetch Run X Fr Gap(proj2 L)U Prior Links T Time(Cells ev rec(proj1 X)Fr Gap)Buf Before GapKey After
Old _ Res Sponge EndTables _ Pa)).
- destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros h site u args Handler Lex Here q Ptr.
assert(Mark:YiiW site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YiiX head u lo site Code Alloc
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Handler(Yac _ _ _ _ Lex)))Mark)
as(top&Pt&Enough&_).
unfold Yo in Ptr;rewrite Ptr in Pt;now injection Pt as<-.
Qed.

Definition YiiZ(op:word 8):Prop:=YiiU op/\w2n op<>85.

Theorem Yiia input ctxt s0 k head high owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
code head=Yi ->YaJ lo(globals head) ->
Yi4 head msg owns ->YqB start lower ->
(forall x,Live x ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Base YiiZ ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiU.
Proof.
intros D start lower U Prior Root Front Before After Code Alloc Query Light Runtime Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)85)as[StoreOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest(conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:YwL Live head a b high).
{ destruct Actual as(-> &Pc&NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_&_&_&_&_&Ready&_).
pose proof(Yii3 start head a b Live high op 85 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1 Cases))))E StoreOp)as Cells.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj1(YiiY input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E
Code Alloc At Cells(YhH y b _ _ _ _ _ _ _ _ _ _ _ _(Runtime y Ly)
(f_equal(@memory 64 _) (eq_sym F))(f_equal(@globals 64 _) (eq_sym F))
(f_equal(@memaddrs 64 _) (eq_sym F))(f_equal(@be 64 _) (eq_sym F)))Pa)).
Qed.
End StoreRows.
End Qwv.

Module QcbN.
Import QuE Qdr.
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
Import Qe7 QpV Qto QfY Qef Qb6 Qar Qkv Qfb Qb3 Qet Qan QnZ QaJ Qbe Qap QbY QaF QbM Qaj QaC QjT QbB Qa4 QQ QaL QbP Qab QjZ Qkz Qai QqG QJ Qac Qag Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qmh Qie Qia QhH Qj1 QkC Qaa QaR QN QG QnI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section DestroyRows.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).

Lemma Yiib input ctxt s0 k lower(head x s t:S)owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->

Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x ->
QbB.driver_prefix head x ->Live x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->
(forall p r,Yay s p r ->YH p ->w2n r+104<=w2n p ->Yvt s p r) ->
P s ->P t/\account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_) &Keys) &
(Full&Stack&Owned&_) &Targets&JournalAt)Visit Lx Store Time Fetch Run Cells Pa.
destruct(JournalAt Visit Lx s Begin)as(_&_&_&_& (e&rr&aa&ak&_&_&_&L) &Core&Links&Journal&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YfT bs tx msg fence first x s ev Begin Target)as T.

pose proof(proj1(Yia start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yko x s bs tx msg fence first _(f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.

pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(proj2(Yia start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(Ca:YaK s ev rec tail).
{ destruct Chain as(Ev0&Cur0&Sp).
pose proof(f_equal(@globals 64 _)Begin)as G;change(globals s=globals x)in G.
unfold YaK;rewrite G;exact(conj Ev0(conj Cur0(Yip x s ev rec _(f_equal(@memory 64 _)Begin)Sp))). }
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(_&item&addr&inner&Place&Gaps&Loc&High&Rows&Sep).
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (top&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Pa as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YiXL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Pa)
as(keep&Start&Sub).
assert(Writers:YiXq s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep YA s lower).
{ refine(YiYF input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address keep lo
D U Prior Site Fetch Run Time Layout(proj2(proj2(proj2 L)))T Journal(Cells ev rec(proj1 X)Fr Gap)Before After Ca Nest X Ptr Buf Res
(Ysy x s bs tx msg fence first ev Begin Log)Work Loc _ _).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q(Sub q I)d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q(Sub q I)d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep Before After
YA s t lower ev rec(path_mapped _ _ _ _ M Site) (proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap
(YcD s ev rec(proj1 X))ltac:(rewrite Run;exact Time) (conj Start Place)Writers Run)
as(((reg& (count&Result) &Floor) &_) &Snap).
split;[|exact Snap].
exists reg;split;[exists count,keep;exact Result|exact Floor].
Qed.

Definition Yiic(op:word 8):Prop:=List.In(w2n op)YnS.

Theorem Yiid input ctxt s0 k head high owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->YqB start lower ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Base Yiic ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live YiiZ.
Proof.
intros D start lower U Prior Root Front Before After Query Light Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)as(Child&Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec(w2n op)255)as[DestroyOp|Other].
2:{ refine(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest _).
destruct Cases as(((((Writer&NotLog) &N71&N93) &NoAccount) &N84) &N85).
unfold YiiH,Yfw in Writer;unfold YmX in NotLog.
unfold Yiic,YnS;unfold YiiP in NoAccount.
cbn[List.In]in Writer,NotLog|-*.
clear - Writer NotLog N71 N93 NoAccount N84 N85 Other.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|exfalso;apply NoAccount;rewrite<-W;solve[auto 6]|tauto]|]);contradiction. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:YwL Live head a b high).
{ destruct Actual as(-> &Pc&NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_&_&Ready&_).
pose proof(Yii3 start head a b Live high op 255 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T)))Ready Edge At Fetch Rest(proj1(proj1(proj1(proj1(proj1 Cases)))))E DestroyOp)as Cells.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj1(Yiib input ctxt s0 k lower head pre a b owns Live D U Prior
(Yn _ _ _ _ _ _ Root At)eq_refl Front Before After Query(Tables pre Lx)
(Heads pre History On ltac:(lia))Prefix Lx(Chains pre History On ltac:(lia))ltac:(lia)Fetch E Cells Pa)).
Qed.
End DestroyRows.
End QcbN.

Module QcbO.
Import Qxh QcUt Qc4 QaE Qat.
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
Import QTS QbUq QbUr QbUv Qb4I QbUp QpV QiF Qar QhB Qd1 Qah QU QrX QaJ QaX Qbe Qb4 QayU QwN QEe QaC QbB Qd5 Qa4 QQ QaL Qab Qcu QJ Qac QcUu Qiv QxL Qb5H Qaa QN QhQ QG Qaz Qby Qfg Qad QbDb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Open Scope N_scope.

Import Qmq QcbF Qdr QcTe QcO Qas QaI Qbj QZ Qaq QY.

Import QaA QcbG QQ2 QbUp.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition Yiie(s:S)lower:=
(Yii5 L s bs tx lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->YHk(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YwL L s a b(lower-1) ->YdD L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma Yiif input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YhA start pl ->w2n pl<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n tx ->
(forall b k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->
Yiie head lower ->
Yii6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M0 Visit Digit PL Key KeyGap LogEnd Sub(Finish&Other);split;[exact Finish|].
intros s t op At Fetch Miss Call Cut Edge Origin Seed Done.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
destruct(classic(Ykf op))as[Test|No].
- destruct(YgLY input ctxt s0 k s t op pl D M0 Site Test Fetch Call Digit(proj2 Seed))as(_&_&_&_&W).
refine(Y5o s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ _;apply W;lia.
- pose proof(proj2 Seed)as(ev&rec&Fr&Lo&Gap&Stack).
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
+unfold w2w in Fetch;rewrite Hash in Fetch.
destruct(YgLO start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(_&_&Mem).
refine(Y5o s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x _ End Away _;apply Mem;[exact Away|lia].
+destruct(N.eq_dec(w2n op)92)as[Load92|Not92].
2:{ exact(Other s t op At Fetch Miss No NotHash Not92(YgCu s op No NotHash Not92 Miss)Call Cut Edge Origin Seed Done). }
unfold w2w in Fetch;rewrite Load92 in Fetch.
destruct(YJZ input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)YA s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&GlobalsKept&Mem).
refine(Y5o s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YSv;lia|lia].
Qed.
End Readers.
End QcbO.

Module QcbP.
Import QcbG Qxh QcUt.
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
Import Qb4I QbUx QbUp QpV Qi4 QfY Qar Qan Qbe QaC Qa4 QQ QaL Qab Qai QJ Qac Qv4 Qov Qjf Qiv QcVh Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcbO Qmq Qdr QQ2 QcJ Qct Qgd Qcu QiF QaJ QaX Qaf QaA QY QiI QU.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition Yiig(s:S)lower:=
(Yii5 L s bs tx lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfw ->evaluate(YA,a)=(None,b) ->lower<clock b ->
YwL L s a b(lower-1) ->YdD L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma Yiih input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n YG<=w2n bs ->
(forall p k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p k ->owns p k) ->
Ykb head lower L ->
(forall x,live_history L head x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
Yiig head lower ->
Yiie bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root Front Sub Fuel Heads(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Cases E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)Yfw))as[Writer|Reader].
{ exact(Other a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymr a(w2n op)).
{ unfold Ymr.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _(Reader Bad)).
- destruct(YGa start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&_).
destruct(YiVb input ctxt s0 k head pre a b lower(w2n op)hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max(proj2 Seed)Kind Fetch E)
as(_&_&W).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
refine(YiTT a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Tables Sub Dom Byte _).
intros top addr H Lo End _ _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply W;lia.
Qed.
End Readers.
End QcbP.

Module QcbQ.
Import QcbG QcbI Qsv QcbH Qb4 Qc4 QcbN Qwv Qxh Qe4 QaS QaI Qar QcbL.
Import Qwq Qcg BBCopy.
Import QcbK Qj1 QcVm QZH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qe7 BBCopy QbS5 Qto QbS4 QbS7 Qb6 Qdg Qau Qet QnZ QcA QbY QbM QcO QjZ Qcz Qag QcZx Qwp QrS QlZ QZH Qie Qia QeN Qkm Qas Qav.
Import Qb4I QbUx QbUp QpV Qi4 QfY Qar Qan Qbe QaC Qa4 QQ QaL Qab Qai QJ Qac Qv4 Qov Qjf Qiv QcVh Qaa QN QG Qad QcbO Qmq Qdr QQ2 QcJ Qct Qgd Qcu QiF QaJ QaX Qaf QaA QY QiI QU QcbP QcbJ Qxs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition Yiii(s:S)lower:=
(Yii5 L s bs tx lower).

Lemma Yiij input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n log+YJ<=w2n tx ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->Yi4 head msg owns ->
Ykb head lower L ->
1<=lower ->YqB start lower ->YZk start lower ->code head=Yi ->YaJ 0(globals head) ->
(forall x,L x ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
Yiii head lower ->
Yiig bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root After Sponge Before Query Fuel Pos Light LaunchReady Code Alloc Runtime Heads Chains Finish;split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)YmX))as[InLog|Nonlog].
2:{ destruct(N.eq_dec(w2n op)93)as[Tstore|Not93].
2:{ destruct(N.eq_dec(w2n op)71)as[SelfOp|Not71].
2:{ destruct(classic(YiiP(w2n op) \/w2n op=84 \/w2n op=85 \/w2n op=255))as[Read|Rest].
2:{ assert(Launch:List.In(w2n op)YnS).
{
clear - Writer Nonlog Not71 Not93 Rest.
unfold Yfw in Writer;unfold YmX in Nonlog.
unfold YiiP in Rest;unfold YnS.
cbn[List.In]in Writer,Nonlog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply Nonlog;tauto|exfalso;apply Rest;rewrite<-W;solve[auto 9]|tauto]|]);contradiction. }
assert(CallKind:(w2n op=244 \/w2n op=250) \/ ((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245))).
{ clear -Launch;unfold YnS in Launch;cbn[List.In]in Launch;intuition congruence. }
destruct Edge as(pre&pc&Prefix&History&On&Iter&Again&Bound&Eq&Pc&NC).
pose proof(evaluate_clock _ _ _ _ E)as Le.
assert(Frame:Yl a=Yl pre)by(rewrite Eq;reflexivity).
assert(Cut:lower<=clock pre)by(rewrite Eq in Le;change(clock b<=clock pre-1)in Le;lia).
assert(AtPre:L pre).
{ destruct Seed as((Heap&Links) &e&r&Fr&Small&Gap&Stack).
split;[split|].
- exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Frame)Heap).
- exact(Yce a pre(eq_sym Frame)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya3(Yl pre)e r);now rewrite<-Frame. }
subst a.
destruct CallKind as[Kind|Kind].
2:{ destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first L Root
(fun z Hz=>ex_intro _ owns(conj(proj1(proj1(proj1 Hz)))Query)))as(Selected&Cr&WarmHead&_).
exact(YiiA input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b op owns
D U Prior Root Prefix(Yn _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut)
(Chains pre History On Cut)Fetch E ltac:(lia)Selected Cr WarmHead Query(proj1(proj1(proj1 AtPre)))
Miss Writer Pc On Iter Again ltac:(lia)NC Kind(proj1(proj1(proj1 Done)))). }
exact(Yii9 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b(w2n op)owns
D U Prior Root Prefix(Yn _ _ _ _ _ _ Root At)Cut AtPre(Heads pre History On Cut)
(Chains pre History On Cut)Fetch E ltac:(lia)Kind(proj1(proj1(proj1 Done)))). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
assert(AtPre:L pre).
{ destruct Seed as((Heap&Links) &e&r&Fr&Small&Gap&Stack).
split;[split|].
- exact(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap).
- exact(Yce a pre(eq_sym Eq)Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(Ya3(Yl pre)e r);now rewrite<-Eq. }
destruct Read as[Read|[LoadOp|[StoreOp|DestroyOp]]].
4:{ destruct Light as(_&_&Ready&_).
replace lower with(lower-1+1)in Ready by lia.
pose proof(Yii3 start head a b L(lower-1)op 255 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E DestroyOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj2(Yiib bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
Cells(ex_intro _ prior(conj Live Floor)))). }
3:{ destruct Light as(_&_&_&_&_&Ready&_).
replace lower with(lower-1+1)in Ready by lia.
pose proof(Yii3 start head a b L(lower-1)op 85 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia))))Ready Edge At Fetch Miss Writer E StoreOp)as Cells.
replace(lower-1+1)with lower in Cells by lia.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj2(YiiY bs pl rows n bo arr tx log buf address msg fence first 0 input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
Code Alloc At Cells(Runtime b Done) (ex_intro _ prior(conj Live(fun _ _=>N.le_0_l _))))). }
2:{ unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj2(YiiT bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre)))Active Prefix AtPre Store ltac:(lia)Fetch E
(ex_intro _ prior(conj Live Floor)))). }
assert(Copy:w2n op=60 ->Yd8 a).
{ intro Need;exact(proj1(YGa start a pre(proj1 M)
(Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Need))))). }
exact(proj2(YiiQ bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b(w2n op)L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Read Copy Sponge
Active Prefix AtPre Store ltac:(lia)Fetch E(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite SelfOp in Fetch.
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
destruct Seed as((Heap&Links) &_).
pose proof(Yf9 a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Heap)as Reg.
exact(proj2(YiiM bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior(Yn _ _ _ _ _ _ Root At)Eq Sponge Before After Query
(proj1 Reg) (Yce a pre(eq_sym Eq)Links)Active Store ltac:(lia)Fetch E
(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite Tstore in Fetch.
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
destruct(Heads pre History On ltac:(lia))as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
destruct(Y9u a bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(items&Rows&_).
destruct Seed as((_&Links) &e&r&Fr&Small&Gap&Stack).
exact(YiVy input ctxt s0 k a b e r bs pl rows n bo arr tx log buf msg fence first first
(n2w 0)address lo items D M(Yn _ _ _ _ _ _ Root At)After Fr Gap Small Stack Links Rows Fetch E). }
destruct Origin as(pre&Prefix&On&Cut&Eq&History).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On ltac:(lia))as((Bank&_) &Packet&_).
pose proof(proj1(YGa start a pre(proj1 M)Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymq start pre Yca lower M(Yae guestAst _ s0 D)U Prior eq_refl
(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as Arena.
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail(conj Ev(conj Cur Spill))))as Current.
destruct Current as(_&_&_&address&lo&prior&_&Live&Floor&_).
exact(proj2(YiiK bs pl rows n bo arr tx log buf address msg fence first lo start pre a b op
M Site InLog Fetch Eq Bank Packet Store Arena Copy After E(ex_intro _ prior(conj Live Floor)))).
Qed.
End Readers.
End QcbQ.

Module QcbR.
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
Import Qk6 QhH QBi QpV Qas Qar.
Open Scope N_scope.

Section Pin.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=F)).

Lemma Yiik s ws kb X:
w2n tx<=lo ->Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb X ->P s ->
exists item,Ydp(item,(lo,address))s bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Low(RT&item&addr&inner&Cache&Gaps&Disjoint&High&Rows&Away)Prior.
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YiXL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner Rows Prior)
as(keep&Start&Sub).
exists item;split;[exact RT|].
exists item,address,keep;refine(conj Cache(conj Gaps(conj Disjoint(conj High(conj _(conj _(conj eq_refl eq_refl))))))).
- unfold Yse;cbn[fst snd];now rewrite N.max_r.
- intros q I;exact(Away q(Sub q I)).
Qed.

Lemma Yiil t ws kb X item:
Ydp(item,(lo,address))t bs pl rows n bo arr tx log buf msg fence first ws kb X ->P t.
Proof.
intros(_&it&addr&keep&_&_&_&_& (reg& (count&Result) &Floor) &_&_&Eq).
change(addr=address)in Eq;subst addr.
exists reg;split;[exists count,keep;exact Result|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_r _ _) (Floor ptr Registered)).
Qed.
End Pin.
End QcbR.

Module QcbS.
Import Qc4 QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qe7 QnY BBCopy BBPc QkP QfY Qar QdC Qau Qet Qan QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM Qaj QcO QbB Qa4 QQ QaL QbP Qcm Qab Qai Qcz QaE Qcu QqG QJ Qac Qag QcVx Qjf Qiv Qe4 QcWH QcWJ QqW QlZ QcWM Qie Qia QcWN QcWS Qtx QcWu QcWv Qj1 QcWx QcVR Qaa QaI QaR QN QG Qat Qaz Qct.
Import QcXE Q0o Qpu Qto Quq Qkz QnI QjZ Qid Qrk Qmh Qef Qkt Qs6 QcXG Qsv QcQv QhH QcVX QkC QnZ Qkb QeN QcXa QcOP QcXm QcXw QjM Qd8.

Import Qk6 Q6Z QtO QcbR Qv4 QcbN QcUu QpV Qxh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition Yiim(head:S)(lower:N)(Live:S->Prop):=
forall x y,live_history Live head x ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbS(dec_clock x)y j ->P y).

Theorem Yiin input ctxt s0 k head high owns(Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n tx<=lo ->
Yi4 head msg owns ->YZk start lower ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->Yiim head lower Base ->
YiiF bs pl rows n bo arr tx log buf address msg fence first lo head lower Live Yiic.
Proof.
intros D start lower U Prior Root Floor Query LaunchReady Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E(Forget a A)(fun T=>Forget b(B T))). }
split;[exact(Steps pre y Past Prefix On Run Enabled Time(Forget _ Lx) (Forget _ Ly)Px)|].
intros pc b a At E F CutEnd(End&Pc&NC)Pa Miss op Fetch Stack Rest Cases.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Heads pre History On ltac:(lia))as Head.
assert(Old:Yrk start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains pre History On ltac:(lia)))))). }
assert(Writer:List.In(w2n op)Yfw).
{ clear - Cases;unfold Yiic,YnS in Cases;unfold Yfw.
cbn[List.In]in Cases|-*;tauto. }
destruct(YaN YI YV(dec_clock pre))as(j&W).
destruct(YiZl input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first owns Live
D Root U Prior Query Tables LaunchReady pre y j Prefix On Run Enabled(N.lt_le_incl _ _ Time)W Lx Ly Old Head
pc b op(NC j)Pc(Yn _ _ _ _ _ _ Root At)Fetch E End Rest Writer Cases)
as(_&_&ws&kb&X&Bundle&Preserve).
destruct(Yiik bs pl rows n bo arr tx log buf address msg fence first lo a ws kb X Floor Bundle Pa)as(item&Pin).
exact(Yiil bs pl rows n bo arr tx log buf address msg fence first lo b ws kb X item(Preserve _ Pin)).
Qed.
End Launch.
End QcbS.

Module QcbT.
Import QcbG Qdr Qaf Qc4 QaE Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qe7 BBCopy BBPc QkP QfY Qar QdC Qau Qet Qan QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM Qaj QcO QbB Qa4 QQ QaL QbP Qcm Qab Qai Qcz QaE Qcu QqG QJ Qac Qag QcVx Qjf Qiv Qe4 QcWH QcWJ QqW QlZ QcWM Qie Qia QcWN QcWS Qtx QcWu QcWv Qj1 QcWx QcVR Qaa QaI QaR QN QG Qat Qaz Qct.
Import QcXE Q0o Qpu Qto Quq Qkz QnI QjZ Qid Qrk Qmh Qef Qkt Qs6 QcXG Qsv QcQv QhH QcVX QkC QnZ Qkb QeN QcXa QcOP QcXm QcXw QjM Qd8.

Import Qk6 Q6Z QtO QcbR Qv4 QcbN QcUu QpV Qxh QcbS QcYH QcY5 Qxs Qjo QnY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Launch.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Theorem Yiio head lower(Live:S->Prop)start:
mapped head ->w2n tx<=lo ->
Yiab start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
Yiim bs pl rows n bo arr tx log buf address msg fence first lo head lower Live.
Proof.
intros M Floor Actions Heads Chains x y History Prefix On Run Enabled Time Lx Ly Px j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(YY4 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Px). }
destruct(YaN YI YV(dec_clock x))as(cost&Work).
pose proof(YP _ _(proj1 M)_ _(Yck head x Prefix))as Code.
pose proof(YD3(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:Yrk start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)
as(_&_&_&ws&kb&X&Bundle&Preserve).
destruct(Yiik bs pl rows n bo arr tx log buf address msg fence first lo x ws kb X Floor Bundle Px)as(item&Pin).
destruct(Preserve _ Pin)as(w&k&Y&Post).
exact(Yiil bs pl rows n bo arr tx log buf address msg fence first lo y w k Y item Post).
Qed.
Theorem Yiip head lower(Live:S->Prop)start:
mapped head ->
Yiab start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yao Yar x=true ->lower<=clock x ->
YhP bs pl rows n bo arr tx log buf msg fence first x) ->
Yii5 Live head bs tx lower.
Proof.
intros M Actions Heads Chains x y History Prefix On Lx Run Enabled Time Ly j Clean.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ exact(YdZ x x y bs tx Same(Yjj x bs tx)). }
destruct(YaN YI YV(dec_clock x))as(cost&Work).
pose proof(YP _ _(proj1 M)_ _(Yck head x Prefix))as Code.
pose proof(YD3(dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:Yrk start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full&St&Own&Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled(N.lt_le_incl _ _ Time)Work Lx History Ly Old Head Diff Actual)
as(_&_&Snap&_).
exact Snap.
Qed.

End Launch.
End QcbT.

Module QcbU.
Import Qcu QuM.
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
Import QaA QcM Q8T QbV Qar QT QU Qcc QkA Qbe QaF QaC QbB Qa4 QaL Qcm Qai Qeh QJ QaV Qac QtQ Qfy QeW QcTT Qiv QqW Qie Qca4 Qb7 Qfc Qcy Qaa QN Qb4y QG Qaz Qct Qb6 QcUu Q0f QYo QpV QQ Qag QcW Qaj Qab Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yiiq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x(packet:word 64) (Live:state 64 HostMemory.HostMemory->Prop):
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
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->
live_history Live head x ->Yao Yar x=true ->lower<clock x ->
(forall a,Live a ->Ycj a) ->
(forall address,YF4 head tx log address ->
YiTQ head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live) ->
forall t before,Yien x t before bs pl rows n bo arr tx log buf msg fence first ->
YsX(w2n packet+96)t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Base Before Hist On Time Placed Edges t before Get.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
assert(Seed:exists address,YF4 head tx log address).
{ refine(Yiev input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_).
intros depth dispatch ended v.
exact(YiOu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address&Seed).
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Tm:lower<=clock launch).
{ pose proof(YaO _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YD QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S B E L;exact(U p x0 f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(P tag x0 sp fp S ltac:(lia))).
destruct(YdAD input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U1 P1 Entry Tm Active Group Call)as(en&mid&rv&h&last&result&_&_&_&Visit&_&_&_&Tables).
pose proof(YWM sys h head(YP _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ Site Visit)(Yn _ _ _ _ _ _ Site Head))as Eq;subst h.
pose proof(Yew0 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head
(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)
(Tables Quiet) (fun _ _ H=>H)Base Seed)as Init.
apply Get;exists address.
exact(YiTR head lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Live
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry Head))Base Before(proj1(proj2(proj2 Seed))) (proj1(proj2 Seed))
Init Placed(Edges address Seed)x Hist On Time).
Qed.
End QcbU.

Module Q5x.
Import Q2r QXi Qv3 Q2Y.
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
Import Qq8 QeG QcL.
Definition Yiir(u:state 64 HostMemory.HostMemory)bs arr:=
Yigz u bs arr/\exists dir,YlK u dir/\
((forall buf tab,FLOOKUP(globals u)YbA=Some(ValWord buf) ->
FLOOKUP(globals u)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
YhcM u u bs arr) /\
(forall buf,FLOOKUP(globals u)YbA=Some(ValWord buf) ->
forall hp w q,Yo u hp ->YbU u hp w q ->YiV bs buf q).


Lemma Yiis(u v:state 64 HostMemory.HostMemory)bs arr:
Yl v=Yl u ->Yiir u bs arr ->Yiir v bs arr.
Proof.
intros Frame(Saved&dir&Layout&Header&Order).
split;[exact(Yih0 u v bs arr Frame Saved)|].
exists dir;split;[exact(Yhcd u v dir Frame Layout)|split].
{ intros Bound;refine(YhcO u v u v bs arr Frame _ _).
- now rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u).
- apply Header.
intros buf tab;specialize(Bound buf tab).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Bound;exact Bound. }
intros key Name hp w q.
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Name.
change(Yo(Yl v)hp ->YbU(Yl v)hp w q ->YiV bs key q).
rewrite Frame;exact(Order key Name hp w q).
Qed.
End Q5x.

Module Q2S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QU QaJ QaX QQ QaL Qab Qcu QJ QCo QcJ QiI QN Qad Qbp Qct Qoy Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv Qmq QcO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

 
Theorem Yiit(s:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
L s ->YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
forall x,QbB.driver_prefix s x ->Yao Yar x=true ->lower<=clock x ->
live_history L s x/\L x.
Proof.
intros M Owned Room Init(Finish&Other)iterState Past.
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya3(Yl y)ev rec);now rewrite E]]]]. }
induction Past as[|pre y Prefix IH On0 Iter];intros On Cut.
- split;[exact(Yi0H L s)|exact(Lf s(Yc4 s)eq_refl Init)].
- destruct(YeQ _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(IH On0 ltac:(lia))as(History&Old).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
enough(NextLive:L y)by exact(conj(history_next L s pre y History Prefix On0 Iter Old(fun _=>NextLive))NextLive).
destruct(YbMU driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Origin:YdD L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z& [Stop|Next]).
*exfalso;destruct(YeQ _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*eapply(Lf fin);[reflexivity|exact Next].
+set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Origin:YdD L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(YeJ a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFu a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[exact(Yi0J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
eapply(Lf out);[reflexivity|exact Next].
Qed.
End Driver.
End Q2S.

Module Q2A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QhB Qd1 QIe QU Qb8j Qh0 QaJ QaX QQ QcI QaL Qab Qcu QcVa Qmq QcVb QkK QcJ QiI QcG7 Qaa QN Qct Qp7 QMf QwA Qqp QcVg Qia QcZ6 QdC Qac QiC QcYp QbG QaA Qar QcYq QfT QcZ9 QcZB Qxs Qb4C QcZE QOu QGX QJ Qao QaF QcZF.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

 
Definition Yiiu(s:state 64 F)lower:=
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<=clock b ->YdD L s a lower ->L a ->
forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->lower<=clock ep ->
forall frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
YyI a dir(w2n tx).

Theorem Yiiv s lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbM bs tx log bo arr floor ->
(forall a,YdD L s a lower ->exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) ->
Yiiu s lower ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YEQ a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
YiVZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Cover Bounds Storage Sites Publish(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Yevo a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(Storage a Origin)as(frames&Head).
pose proof(Sites a b At Done E Cut Origin(conj Ga Sa)ep Epi Time frames Head)as Keep.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:YjT a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]. }
exact(YibO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi
(YibU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(Yice bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMM ep b Run)].
exact(YiVI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b
(YQ _ _ _ _ Epi Ma)Owned Room Run Ge).
- assert(Restore:Yich ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfL).
{ intros q args site ls rt rv z Hit Here Enter call Ev TimeZ Reg Lnk Different.
pose proof(Yicq bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed.
destruct Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Yicr bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YQ _ _ _ _ Epi Ma)Bounds Seed
(YfgA ep site call eq_refl(@Yid2 F ep ev q site args(YQ _ _ _ _ Epi Ma)Ae Fr Hit Here))). }
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi02 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfL ep Path(Publish a At Names))as All.
exact(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path
(Yici ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfL(YQ _ _ _ _ Epi Ma)Cover Room Bounds Restore)All).
Qed.
End Driver.
End Q2A.

Module QcbV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QT QU QbG Qjd Qan QQ QcI Qab Q6z QJ QaV Q2g QvV QcJ QiI QcG7 QiD QcGB Qaa QHJ QG Qad Qct Qae QdA.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yiiw:=
forall call site fin hp ptr len value,
reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb5 20 owns key) ->reached(Yh guestFn_set_code)call YiD site ->
Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
let top:=Yab hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->
evaluate(YiD,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(Yah owns hp top) ->Yaw site ->
reg fin(Yah owns hp top) /\Yaw fin.

Theorem Yiix start:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
Yiiw ->
forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb5 20 owns key) ->
Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns/\Yaw call ->reg fin owns/\Yaw fin.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links).
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfsq call fin hp len _ _ _ value Mc Ptr Max Len(Yfst start call M Base To)Run)
as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yah owns hp top)).
{ refine(Yhpo call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n YG)Mc Init Prefix Ptr H(Ylo _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yaw site).
{ refine(YMA call site bs tx msg fence first hp top owns hp 0(w2n YG)
(proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Low High _;exact(Mem a Low High). }
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))
Small Range(proj1 Room)H Exec Cut' Group L)as((Gr&Cat) &Keep).
split.
- refine(Yf9 last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(Yd0 last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- exact(Yce last fin Last Keep).
Qed.
End Hash.
End QcbV.

Module Q35.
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
Import QaA Qgd Qar QT QFr QEP QU QdC QbG QQ Qab QdA QJ QaV QCo Q12 QcJ QiI QYR QJ5 Qad Qbp QaW QB9 Qct.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yiiy {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
reg v/\Yaw v) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->reg t/\Yaw t.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s/\Yaw s).
refine(YZx en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R&W);split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce s z E W).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R&W).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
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
exact(conj Rt L).
+exact(Clear u v value At R W Eval ltac:(lia)).
Qed.
End Q35.

Module Q3V.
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
Import QaA QgG Qgd QgZ Qar QY QT QSg QdC QbG QdI QZ QQ QXM Qab QaV Qac QCo Q3J QvV Q3U QcJ Q3x QiI QXE Qaq Qaz QaQ Qad Qbp QaW QB9 Qct.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yiiz {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->reg t/\Yaw t.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgG.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlF;lia).
set(P:=fun s:state 64 F=>reg s/\Yaw s/\Yj s tx 32=Yj en tx 32).
enough(Result:P t)by exact(conj(proj1 Result)(proj1(proj2 Result))).
refine(Yhpr en t P ret Map Run _ _ _(conj Init(conj Links eq_refl))).
- intros s z E(R&W&Cell);split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Yce s z E W)|change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;exact Cell].
- intros b u v value Kind At Eval(R&W&Cell).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym3 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhpv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YidQ en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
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
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia|lia].
Qed.
End Q3V.

Module QcbW.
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

Lemma Yij0 {F}(entry call:state 64 F)msg ptr(watch:word 64->Prop) (owns:word 64->N->Prop):
watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key/\Yb5 20 owns key) ->
Yhpj entry msg watch call ptr ->exists key,Ya call(strlit "addr")key/\Yb5 20 owns key.
Proof.
intros WatchMsg(key&AtEntry&OwnedKey)Origin;exists key;split;[|exact OwnedKey].
destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k0&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address.
Qed.

Theorem Yij1 input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->Ygm start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
Yiiw root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(wide:=Yah owns hash top).
set(bytes:=w2n stop-w2n packet).
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(Good:=fun x=>reg x/\Yaw x).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(Yfsm site Good tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init Links)).
- intros x y E(R&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yty x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YXV hash top hash 32 Al(Ylo _ _) (N.le_refl _)Fit a W). }
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidO x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y4N tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y4N;cbn[List.In];tauto)
ltac:(unfold Y4N;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
exact(conj Rt L).
- intros body x out v Kind Visit K(R&Prev)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct Kind as[->| ->].
2:{ pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
refine(Yiiy x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room Names Geo _ R Run ltac:(lia)Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo0 input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymb root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(Yiiz u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room Ju Geo Buf0 KeyEnd Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as Get.
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygm start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
assert(Sub:forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)
by(intros b n B;left;exact(Base _ _ B)).
exact(YiV3 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(Y98 _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End QcbW.

Module QV6.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QiD QN QG Qaz Qd0.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.

Theorem YHj input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt en log ->
YUG root ->Ygm start root en ->
reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->
YEQ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected root.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names Stable Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yqu x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
pose proof(Yij1 input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Bounds Names Stable Origin Root Room)as Hashed.
destruct(Yiix root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start M(Qau.Yae _ _ _ D)Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Hashed
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Rt&Ct) &Lt).
exact(conj(conj(Yd0 fin bs tx msg fence first wide protected Sub Rt)Ct)Lt).
Qed.
End QV6.

Module QcbX.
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


Let Limit:=fun x:state 64 F=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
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
(Lf pre mid Frame Old) (Lf(YcQ(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (Ynv dir(w2n arr+128) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Origin:YdD L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(YjJ(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(YeJ a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFu a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(Ynv dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YwL L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(YjJ(dec_clock pre)out pc)out eq_refl Next)
(Ynv dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)).
Qed.
 
Theorem history_reads_from_sites(s:state 64 F)lower:
mapped s ->history_read_sites s lower ->Yic0 L s dir(w2n tx)lower(w2n arr+128)sel.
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
forall b len,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->
forall p,YB b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YA4 L s dir(w2n tx)lower(w2n arr+128)sel M Seed
(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)
as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End QcbX.

Module QcbY.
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
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 F=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).


Lemma band_read_keep(x y:state 64 F):
L x ->Limit x ->w2n arr+128<=floor ->
(forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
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


Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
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
YhA start pl ->w2n pl<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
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
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgLO start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)
as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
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
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[unfold YSv;lia|lia].
Qed.
End History.
End QcbY.

Module QcbZ.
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
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.


Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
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
w2n YG<=w2n arr+128 ->w2n arr+128<=floor ->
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
End QcbZ.

Module Qcba.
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
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Lemma history_journal_words a b:
Y7 a bs tx msg fence first sel ->
Y3M bs arr tx msg fence first dir a ->
w2n(YE bs)+64<=w2n arr+128 ->w2n log+YJ<=w2n arr+128 ->
(forall x,w2n arr+128<=w2n x ->w2n x+8<=w2n tx ->
journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Max&Frozen&_&Span)Key End Words.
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
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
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
apply(history_journal_words a b(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl) (Yibs a bs arr tx msg fence first dir sel(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound)Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
End History.
End Qcba.

Module Q9q.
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
Import Qjl QaA QHK Qb6 QYi QT QU Qan QgL QbT QwZ Qai QJ Qgr QcOc Qnx Qaa Qbj QaI QaR QN QG Qbp Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,YiDh s bs tx key ->Ya s(strlit "addr")key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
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
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yd5 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YoN s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(YfZ s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yam t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O bs s t).
{ refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\
Y7 u bs tx msg fence first O/\frozen O bs s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycl u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya1 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Yti u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key(YnC s en tx 8 20 key Fr TxKey)
(YnC s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)
as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Q9q.

Module Qcbb.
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
Import Qef QbgK QL3 Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag Q9q QS8 QUG Qaa QaR QN Qaq QkE Q7Y QG Qae.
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
forall addr,w2n bs<=w2n addr ->w2n addr+8<=scratchStart ->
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
End Qcbb.

Module Qcbc.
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
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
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
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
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
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&Journal).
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
(Yt8 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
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
End Qcbc.

Module Qcbd.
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
Import QmG QaA QaB QjA QbHK QbVx QbN1 Qar QY QT Q1X QU QDr QcA QZ Qap QaF QQ QbP QR1 Qbn Qac Qbz QiD Qbo Qmc QaR QN Qaq Qas Qc0 QhR Qad Qcp Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Lemma Yij2 {F}(s t:state 64 F)ev r hp addr ret bs tx msg fence first(owns:word 64->N->Prop):
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Y7 s bs tx msg fence first owns ->
forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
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
intros p len x Own Cell.
refine(eq_trans(f_equal(fun z=>memory z x)(eq_trans EndFrame Inner))_).
exact(proj1(proj2(YfyK en fin bs tx msg fence first r hp addr(n2w 1)rv owns BsR TxR MsgR Men
(Yg7 s en bs tx msg fence first owns eq_refl Init) (or_introl S152)
(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall))p len x Own Cell).
Qed.

Lemma Yij3 {F}(s t:state 64 F)ev r hp addr c ret bs tx msg fence first(owns:word 64->N->Prop):
YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Y7 s bs tx msg fence first owns ->
forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)EndFrame)_).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(eq_trans(f_equal(fun z=>memory z x)Inner)_).
exact(Yij2 en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168(YhG s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(Yg7 s en bs tx msg fence first owns eq_refl Init)p len x Own Cell).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;reflexivity.
Qed.

Lemma Yij4 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->
forall owns,Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first owns/\
forall p len x,owns p len ->YB p len x ->memory t x=memory s x.
Proof.
intros M Original Name C0 E owns Rt.
pose proof Original as(N&Ix&LF&LH);pose proof Name as Addr;pose proof C0 as C.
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
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
{ destruct(QbVx.YgNg s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Original Name C0 E owns Rt)as(more&Final&Sub).
exact(Yd0 t bs tx msg fence first more owns Sub Final). }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)Ft)_).
exact(Yij3 en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR(Yg7 s en bs tx msg fence first O eq_refl RO)p len x(or_introl Own)Cell).
Qed.
End Qcbd.

Module Qcbe.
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

 
Section Prefix.
Context {F:Type}(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch(s:state 64 F):=
memory s addr=memory origin addr/\
exists owns,Y7 s bs tx msg fence first owns/\Qxe.tracked owns bs addr.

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
reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
let Rows:=read_watch h bs tx msg fence first addr in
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
as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(watch_operand h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(YfgG _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(watch_frame h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(YfgE _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(watch_operand h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(watch_stack h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(watch_stack h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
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
apply(watch_frame h bs tx msg fence first addr last l3 Ft).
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
assert(RowsE:Rows en)by exact(watch_frame h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:Ya3 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia)Ben Kaddr Body RowsE).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(Y6y input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_&owns&R&Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Body ltac:(lia)Sponge _(or_introl(or_intror(conj Hi Fit)))Kaddr(proj1(proj2(proj2(proj2 Ben))))owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(watch_stack h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct(path_mapped _ _ _ _ Ms Next)Fr
(YhZ z u6 ev rec eq_refl(proj1 HZ))Tail Lf
(watch_frame h bs tx msg fence first addr z u6 eq_refl(proj2 HZ))).
Qed.
End Qcbe.

Module Qcbf.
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
Local Opaque evaluate Yi guestAst.

Theorem history_code_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
forall owns,Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first owns/\
forall ptr len a,owns ptr len ->w2n buf+64<=w2n a ->YB ptr len a ->memory t a=memory s a.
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
right;unfold YB in Cell;lia.
Qed.
End Qcbf.

Module Qcbg.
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

Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall origin addr,w2n(YE bs)+64<=w2n addr ->
read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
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
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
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
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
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
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End Qcbg.

Module Qcbh.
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

Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\read_watch h bs tx msg fence first addr t \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\read_watch h bs tx msg fence first addr u/\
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
{ left;exact(conj Done(watch_operand h bs tx msg fence first addr h t Lim H Init)). }
pose proof(watch_operand h bs tx msg fence first addr h u3 Lim H3 Init)as W3.
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(Qcbe.watch_frame h bs tx msg fence first addr l3 t F3
(Qcbe.watch_stack h bs tx msg fence first addr Ye8 u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf W3)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(Qcbe.watch_stack h bs tx msg fence first addr Ye8 u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I W3)as W4.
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
End Qcbh.

Module Qcbi.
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

Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n addr+8<=scratchStart ->read_watch o bs tx msg fence first addr x ->
read_watch o bs tx msg fence first addr t.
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
intros Lim W;refine(watch_forward o bs tx msg fence first addr x t _(Low addr Lim)W).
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
End Qcbi.

Module Qcbj.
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

Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->Yd8 h ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n(YE bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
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
pose proof(Qcbe.watch_frame h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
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
End Qcbj.

Module Qcbk.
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
Yaj bs tx ->forall addr,w2n(YE bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch s bs tx msg fence first addr s ->memory t addr=memory s addr.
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
assert(Init:read_watch h bs tx msg fence first addr h).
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
End Qcbk.

Module Qcbl.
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
Import Qzw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Definition history_buffer_reservations {F}(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=
forall X,Y7 x bs tx msg fence first X ->
Y7 y bs tx msg fence first X/\
forall b len a,X b len ->sel b len ->w2n(YE bs)+64<=w2n b ->YB b len a ->memory y a=memory x a.

Lemma history_buffer_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:
Yl y=Yl x ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya1 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.

Lemma history_buffer_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:
history_buffer_reservations x y bs tx msg fence first sel ->
history_buffer_reservations y z bs tx msg fence first sel ->
history_buffer_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma history_buffer_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:
Yb6 x y bs tx msg fence first ->
(forall a,w2n(YE bs)+64<=w2n a ->w2n a+8<=w2n Yz ->memory y a=memory x a) ->
history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;lia.
Qed.
 
Lemma history_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
Yam c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
history_buffer_reservations c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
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
refine(history_buffer_reservations_trans c e _ bs tx msg fence first(fun _ _=>True) (history_buffer_reservations_low c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(history_buffer_reservations_trans e u2 _ bs tx msg fence first(fun _ _=>True)_(history_buffer_reservations_frame u2 _ bs tx msg fence first(fun _ _=>True)Final)).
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
Theorem history_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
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
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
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
{ intros G W;refine(history_buffer_reservations_low x z _ _ _ _ _ _(YKs x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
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
refine(history_buffer_reservations_trans x c z bs tx msg fence first _(history_buffer_reservations_frame x c _ _ _ _ _ _ eq_refl)_).
pose proof(history_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yit x c fl ev a' b' eq_refl Car)L
Order(YhH x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=
forall X,Y7 x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n(YE bs)+64<=w2n b ->YB b len addr ->
memory z addr=memory x addr.

Theorem history_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->history_load_words x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->
qbb h ev rec t/\history_load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=history_load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(YhzM I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(history_buffer_reservations_frame h h _ _ _ _ _ _ eq_refl))Q Run Good).
- intros x z E D B[Prior|Result];[left|now right].
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _ _)).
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
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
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
left;refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior
(history_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qcbl.

Module Qcbm.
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
Import ListNotations.
Local Opaque evaluate.

Definition history_load_reads(s:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec(sel:word 64->N->Prop):=
let Pass:=fun x y=>history_buffer_reservations x y bs tx msg fence first sel in
forall g,reached YA s(Yh guestFn_op_sload)g ->Yl g=Yl s ->
forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words x z bs tx msg fence first sel.

Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec(sel:word 64->N->Prop)bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Yay sys ev rec ->YH ev ->
Ydb sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
YkB sys bs pl rows n bo arr tx log builder msg fence first ->
Ygj sel sys ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->
history_load_reads sys lower bs tx msg fence first ev rec sel.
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
Mx Rx' Skx Order ltac:(unfold YB in Cell;lia)_ _ Run).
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
intros u m c l(-> & ->)Hit;exact(Sep c l Hit).
Qed.
End Qcbm.

Module Qcbn.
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
Import Qb6 QT Qah Qkv Qvr QcKG Qfb Qet QaJ Qap QbM Qaj Qa9 QwN QEe Qkb Qsu QdH QQ QbT Qab Qai Qc8 Qao QJ Qag Qfy Qm7 Qcbl Qcbm QcKx QS8 QUG Qaa QN Qa2 QG Qaz Qby Qae.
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
history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
pose proof(proj1(Yi2j input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner))as Head.
assert(Get:history_load_reads s lower bs tx msg fence first ev rec sel).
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
assert(Post:qbb g ev rec y/\history_load_words g y bs tx msg fence first sel).
{ refine(history_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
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
history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
refine(history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
D Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear _).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&_&_&Thp&Fm&Size&_).
intros base len Pick;specialize(Sizes base len Pick);lia.
Qed.
End Qcbn.

Module Qcbo.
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
Import Ql7 QcM Qjg QfJ Q1S Qfn QEl Qar QAZ QrP QnZ QaC Qb9 Qfy QZH QpL Qia QyB QeN QaR Qaq Qas QhH Qm7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yij5(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
Y7 s bs tx msg fence first sel ->
Ygj sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->
w2n bs<=w2n log ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)
Own Clean Ends Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>sel b len \/YnP ws item b len).
assert(Clear:forall q,List.In q inner ->Yav X q).
{ intros q I.
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ destruct(Ends b len W)as[Old|[From To]].
2:{ pose proof(proj2(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)
fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
unfold YU in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIt s hp q d size Rq Seg));lia. }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yk2 s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIt s hp q d size Rq Seg));lia. }
assert(Base:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split;[exact Own|].
exists item,address,inner.
exact(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj(Clean ws item Cache)(conj Base Clear))))).
Qed.

Theorem Yij6(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
Y7 s bs tx msg fence first sel ->
Ygj sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
w2n bs<=w2n log ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder Storage Own Clean Ends.
exact(Yij5 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Own Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcbo.

Module Qcbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql3 QT Qax QcG Qft QfO Q2b Qao QJ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import SourceSemantics Parameters.
Import list.
Import QbT4 QbEi Qjg QZ5 QcM QcJi QcJl QaJ Qai QG Qcd Qas Qa8 Qby Qaz QY QQ Qaj Qab Qaa Qa2 QaI Qd5.
Import ListNotations.

Import QcJm QaA QhH QbgP Qb6 Qaq QcJg QaR QZ Qar.
Import lemmas.
Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Ya9 start ws ->w2n ws<=w2n base ->Yav(Y8F base len)item ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
216<=w2n bs ->Y7 c bs tx msg fence first X ->
X base len ->w2n(YE bs)+64<=w2n base ->YB base len watch ->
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
ltac:(unfold YB in Cell;lia)_ _ Run).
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
End Qcbp.

Module Qcbq.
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
Import Q1S QbgZ Qb6 QbEi Qtz QEl Qar QT QU QrP QaJ QaC Qa8 Qai QJ Qcd Q6Z Qfy QcWE QpL QcWD QhH Qvu QN Qaq Qas QG Qaz Qby Qad QcWi Qcbp QcJn QcJl QeN Qjg.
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
forall base len watch,X base len ->w2n(YE bs)+64<=w2n base ->
YB base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(YiXO body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT&item&address&inner& (Place&Cache) &_&_&Clear&_).
pose proof(Yk2 c ws bs item(proj1 Cache)Place)as(_&Bound).
assert(Low:w2n ws<=w2n base)by(destruct Order;lia).
assert(Sep:Yav(Y8F base len)item).
{ intros u m d size(-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> &_&_&Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia)RT Own High Cell Run).
Qed.
End Qcbq.

Module Qcbr.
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
Import QaA QKx Qb6 QYi QT QU Qan Qaj QOd QQ QbT QsN QnT QVn Qab Qai QJ QiD Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qxe.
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
Y7 t bs tx msg fence first X/\frozen X bs s t.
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
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5w en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:Yam t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O bs s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_&Own&Keep).
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros a(Lo&b&len&R&C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qcbr.

Module Qcbs.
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
Import Qhh QbZX Qb6 Qc7s QY QU QrP QaC QQ Qb9 QcJd QaR Qaq Qas Qawo QaQ Qbt QaW Qae.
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
forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->
memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(Yhy5 s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhaK en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
(Ya1 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ right;exact High. }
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
End Qcbs.

Module Qcbt.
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
Import QY QbUU Qcbr Qcbs Qxe.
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
forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->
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
{ apply Keep;split;[unfold YB in Cell;lia|exists base,len;auto]. }
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s),
<-Stable,<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret X
Me(YCV en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Pos Tail(Ya1 after en _ _ _ _ _ Frame X RaX)
Away base len watch Own High Cell).
Qed.
End Qcbt.

Module Qcbu.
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
Import Qjl QbYV Qhh QbZ2 Qb6 QbZH Qiz Qar QY QT Qan QaJ Qap Qm5 QgL QQ QsN QnT Qai Qao QJ Qcd QeI QcKd QcKS QhH Qvu QcWq Qaa QaI QN Qa2 QG Qae Q6Z QcWT Qcbt QaC Qaq Qas.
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
forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->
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
End Qcbu.

Module Qcbv.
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
Import Qjg Qar QT Qun Qvz Qap Qh3 QaC QdH QQ Qa8 Qab Qao QJ QcJb QhH Qvu QcWX QN Qa2 Qaz Qby Q6Z QcWT Qcbl Qaq Qas QaI.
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
forall base len watch,X base len ->w2n log+YJ<=w2n base ->YB base len watch ->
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
pose proof(history_warm_storage e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
ltac:(lia)Mx Fr Name(All site x Lex) (Yit x e fl ev c d eq_refl Car)L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I ltac:(lia)Cell).
Qed.
End Qcbv.

Module Qcbw.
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
Import QbgP QbMy Qw3 Qbgc QbTk QbTn QbU8 QbTo QbMu QEl Qar QT Qce Qap QaC QaU QAA QQ Qa8 Qao QJ QhH Qvu QN Qa2 Qaz Qby Qae Q6Z QcWT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem history_store_flow(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:
let I:=fun x=>Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory h watch in
w2n watch+8<=scratchStart ->w2n log<=w2n watch ->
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
- apply Block;right;lia. }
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
End Qcbw.

Module Qcbx.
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
Import Qir QZ6 Qw3 QbMS QDI Qar QT Qah QU QaJ Qap QaC QaU QcJu QQ Qbm QaE Qcg QJ Qac Qag QhH Qoy Qiu QmS QN QGL Qat Q6Z Qjg QcWT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yij7(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X watch:
let builder:=BuilderKeyBuffer buf in
let I:=fun x=>Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory s watch in
w2n watch+8<=scratchStart ->
eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached YA s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->
I y/\Ya3 y ev rec) ->
evaluate(YA,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder I Below Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=Ya0 s(n2w 85)).
pose proof(YiO YA s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yaf r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yl z=Yl y/\I y/\Ya3 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw YA s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(Yzv YA s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Same) &Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y/\be x=be y/\
(forall name,List.In name Yiy ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YSY u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom&Byte&Keys&Words).
assert(Data:memaddrs v=memaddrs u/\be v=be u/\
(forall name,List.In name Yiy ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_&D&B&K&_)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D&B&K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(Yfx2 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;
split;[exact(YcN y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];
split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|
exact(YhZ y z ev rec(f_equal(@Yy _)SF)Stack)])Call)
as(Next& (Dm&Byte&Keys&Words) &_).
now rewrite(Words watch Below).
Qed.
End Qcbx.

Module Qcby.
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
Import QaA Qid QkP QGb QIF QfJ Qw3 QbgZ Qef Qb6 Qfn QbUU QDI QbEi Qtz Qiz Qar QY QT Qkv QNW Qfb Qet Qan QnZ QaJ Qap QaF QbM Qaj QwN QEe QaC QgF Qsu QdH QQ QbT Qab Qkz Qai Qao QJ QeI Qac Qag QcKg Qfy QcWb QRv QcKc QcKd QcKS Qia QyB QhH QcWV Qvu QcWi QcWj QcWp QcVJ QcWY QcWr QcKu QeN Qaa QaI QaR QN Qa2 QG Qaz Qby Qru QaQ Qct Q6Z QcWs Qcbo Qcbq Qcbu Qcbv Qcbw Qcbx Qm7 Qaq.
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
forall base len watch,sel base len ->w2n log+YJ<=w2n base ->YB base len watch ->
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
assert(Below:w2n watch+8<=scratchStart)by(pose proof(Ends base len Own);unfold YB in CellW;lia).
assert(Above:w2n log<=w2n watch)by(unfold YB in CellW;lia).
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
(forall ptr width a,sel ptr width ->w2n(YE bs)+64<=w2n ptr ->YB ptr width a ->
memory y a=memory x a) ->BundleY/\memory y watch=memory h watch).
{ intros(R&_&Keep);exact(conj R(eq_trans(Keep base len watch Own ltac:(lia)CellW)Prior)). }
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- refine(Still(YiXA h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY)_).
exact(history_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY base len watch Own High CellW).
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
Lex Here En Sponge Before After Track RunY EndY Pre base len watch Own High CellW). }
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
forall base len watch,sel base len ->w2n log+YJ<=w2n base ->YB base len watch ->
memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends.
exact(history_store_dispatch_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D
Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcby.

Module Qcbz.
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
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->memory b p=memory ep p) ->
(forall base len,sel base len ->24<=len) ->
Ye3 dir(w2n arr+128) (w2n tx)sel a ->
exists hp parts records zones index,Yo a hp/\w2n hp<=w2n Yz/\
Yqw a dir(w2n tx)parts records zones index/\
(forall base len,(sel base len/\w2n arr+128<=w2n base/\w2n base+len<=w2n tx) ->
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
M Links Bounds Storage Epi base len ltac:(lia) (Sizes base len Pick)High p Cell).
Qed.
End Finish.
End Qcbz.

Module Qcc0.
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
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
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
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YB base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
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
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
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
(Yt8 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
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
End Qcc0.

Module Qcc1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3N QaA Qar QU QcG9 Qb3j QbG Qan Qaj QQ Qab Qai QdA Qaf QJ Qwy Q1e QcJ QcGA Qaa QN Qaq QG Qb3M Qd0 Qf7 Qgg Qbp Qad Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem Yij8(Choice:YUs deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yeqx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Y6R deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0k input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Bounds a W)as L.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YjQ x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDq x z a v C);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets&Wit).
enough(Both:Q mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGA.pre_getter_checked])
Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R)a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R)a W)(Prev a W)).
- split.
+intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcc1.

Module Qcc2.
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

Import QcZP QcZQ QcZO Qcc1 Qaq QN.
Local Opaque evaluate Yi guestAst.

Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->Ygm start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall region size watch,owns region size ->YB region size watch ->
w2n arr+128<=w2n region ->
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
ltac:(intros q ->;destruct Cell;lia)ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Qcc2.

Module Qcc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR QT Qa3 QU Qqg Qap Qa1 Qcb QQ Q6z Qaf QJ Qyg Qac Qbo QN QHJ Qad Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem Yij9 {F}(s t:state 64 F)hp n st pad frontier ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "code_len")n ->Yb4 s st pad frontier ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(Yh guestFn_set_code)s YiD en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s/\be en=be s/\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(YiD,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdT en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(Ydq q rest c last ret(Ymh q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb4 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb4;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Yc1 c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPg(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbG k _(@Ybx F k 6)deposit_hash_statement(All k K)c u None(YP _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfso c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YP _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yz);lia.
Qed.
End Qcc3.

Module Qcc4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import lemmas.
Import extra.
Import QY QT QbL9 Q5u Qa3 QU QZ Qap QcH Qpe QQ Qab QbLB QbL Qaf QJ Qyg Qac Qbo Qaa QN QbLA QHJ Qad Qbp Qaip Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YijA {F}(s t:state 64 F)hp hash ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "h")hash ->
evaluate(YYl,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YYl s(Yh guestFn_modify_state_commit)en/\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold YYl in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydq q rest s _ _(Ymh q eq_refl)Run)as(u&Copy&Tail);
pose proof(reached_child YYl s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Ydcw s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ylt(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydq q rest u _ _(Ymh q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybd u _ _ _ Au)).
destruct(ProofBatch0088.QbL9.Yfsg u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yo;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yz);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydq q rest v _ _(Ymh q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Yc1 v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Ypb _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Ylt(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd4r s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbG key _(Ybx key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import extra.
Import Parameters.
 
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiD.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem YijB t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y4M YHD panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfsh).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(Ydq g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiD s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yqd _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YHD s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y4M YHD panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfsk s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YQ _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot
(Transfer s x _ _ M Fm ltac:(intros k L;apply G;cbn in L;intuition congruence)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)
by(intros key K;unfold Ya;rewrite(Ylt(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ylt(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)
by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YijA c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YQ _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (Yn _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End Qcc4.

Module Qcc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd QbEd Qar QT QU QdC QbG Qjd QQ Qab QdA QJ QaV QcZS Qcc4 QCo Q12 QcGI QcJ QiI QiD Qaa QaR QN QHJ Qad QaW Qct Qae.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate Yi guestAst.

Lemma YijC {F}(x y:state 64 F)w:YidS x y ->Y04 x w ->Y04 y w.
Proof.
intros Keys(fp&sp&Fp&Sp&Rest);exists fp,sp;split;[rewrite Keys;[exact Fp|cbn;tauto]|].
split;[rewrite Keys;[exact Sp|cbn;tauto]|exact Rest].
Qed.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YijD(watch:word 64):=
forall call site fin hp ptr len value,
reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb5 20 owns key) ->reached(Yh guestFn_set_code)call YiD site ->
Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
let top:=Yab hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->
evaluate(YiD,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(Yah owns hp top) ->Yaw site ->
Y04 site watch ->YidS site fin/\memory fin watch=memory site watch.

End Hash.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).

Lemma YijE:
mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->w2n msg+176<=w2n packet ->
scratchStart<=w2n watch ->
YidU root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
YijD root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room High Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links Order.
set(wide:=Yah owns hash top).
set(reg:=fun st:state 64 F=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yaw x) /\YidS site x/\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(YijB site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links) (conj(fun _ _=>eq_refl)eq_refl)))).
- intros x y My E((R&W) &K0&Prev);split;[|split;[intros k I;rewrite(f_equal globals E:globals y=globals x);exact(K0 k I)|now rewrite(f_equal memory E:memory y=memory x)]];split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys Hi((R&W) &K0&Prev);split.
2:{ split;[intros k I;rewrite Keys;[exact(K0 k I)|right;right;exact I]|now rewrite Hi]. }
split.
+refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yty x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &K0&Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YXV hash top hash 32 Al(Ylo _ _) (N.le_refl _)Fit a W). }
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidO x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y4N tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y4N;cbn[List.In];tauto)
ltac:(unfold Y4N;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
split.
+intros k I;rewrite(YidT _ x out v(or_intror eq_refl) (proj1(path_mapped _ _ _ _ M To))Run k I);exact(K0 k I).
+pose proof(Yp3 x bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 x bs tx msg fence first wide _(fun b n B=>or_introl(Base b n B)) (proj1 R)))as Layout.
destruct Geo as(Lo&Hi&Arr&Tx&_).
exact(eq_trans(YfaF root entry x out bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first
Y4N tab hash v desc M Layout Lo ltac:(lia) (proj1 Names)(proj2 Names)
ltac:(unfold tx_rows,Y4N;cbn[List.In];tauto)Slot Tab Key Val To Run watch High)Word0).
- intros body x out v Kind Visit K(R&K0&Word0)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia) (YijC site x watch K0 Order))as(New&Keys&Keep).
exact(conj New(conj(fun k I=>eq_trans(Keys k I)(K0 k I))(eq_trans Keep Word0))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End Qcc5.

Module Qcc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QbG Qjd Qan QQ Qab QdA QJ QaV Q2g QcZS Qcc3 Qcc5 QvV QcJ QcGB Qaa QG Qct Qae.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Theorem YijF start(watch:word 64):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
scratchStart<=w2n watch ->YijD root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key/\Yb5 20 owns key) ->
Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns/\Yaw call ->Y04 call watch ->YidS call fin/\memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links)Order.
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yij9 call fin hp len _ _ _ value Mc Ptr Max Len(Yfst start call M Base To)Run)
as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yah owns hp top)).
{ refine(Yhpo call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n YG)Mc Init Prefix Ptr H(Ylo _ _)ltac:(lia)Room Bfloor Floor Ifloor _ Dom Byte(fun a A B=>Mem a A(or_introl B)));intros k K;apply Keys;cbn[List.In]in K|- *;tauto. }
assert(Cut':lower<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yaw site).
{ refine(YMA call site bs tx msg fence first hp top owns hp 0(w2n YG)
(proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound(or_introl High)). }
assert(Ks:YidS call site)by(intros k I;apply Keys;right;right;right;right;exact I).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))
Small Range(proj1 Room)H Exec Cut' Group L(YijC _ _ _ Ks Order))as(Kf&Keep).
split.
- intros k I;rewrite(f_equal globals Last:globals fin=globals last);exact(eq_trans(Kf k I)(Ks k I)).
- rewrite(f_equal memory Last:memory fin=memory last),Keep.
destruct Room as(R1&R2);change(w2n Yz<=w2n watch)in Low.
apply Mem;[|right;lia].
assert(w2n YG<=w2n Yz)by(apply N.leb_le;vm_compute;reflexivity);lia.
Qed.
End Hash.
End Qcc6.

Module Qcc7.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import panProps.

Import Qcc6 Qcc5 QcZS.
Local Opaque evaluate Yi guestAst.

Theorem YXp input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt en log ->
YUG root ->Ygm start root en ->
reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->
forall x y hp len rv,reached root en(Yh guestFn_set_code)x ->
YXQ bs tx msg fence first x ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->
Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->
Yaw x ->
forall watch,scratchStart<=w2n watch ->Y04 x watch ->
YidS x y/\memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut(Rx&Catalog)Prev watch High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yqu x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
refine(YijF root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start watch M(Qau.Yae _ _ _ D)Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)High _
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)Order).
refine(YijE root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
Me Broad Geo Names Stable Room High _).
exact(YidV input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Geo Names Stable Origin Root Room watch High).
Qed.
End Qcc7.

Module Qcc8.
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

Local Opaque evaluate Yi guestAst.

Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt en log ->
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
forall b l watch,more b l ->w2n arr+128<=w2n b ->YB b l watch ->
memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(Rx&Catalog)Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);
pose proof(Yqu x bs tx msg fence first protected more Rx Tgt)as Tables;
assert(Sub:forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)
by(intros b size O;left;exact(Protect b size O)).
- pose proof(YHj input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Sub KeyEnd Geo Names Stable Origin Root Room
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
End Qcc8.

Module Qcc9.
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
Import Ql7 QcM Qjg QfJ Q1S Qfn QEl Qar QAZ QrP QnZ QaC Qb9 Qfy QZH QpL Qia QyB QeN QaR Qaq Qas QhH Qm7 Q1X.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YijG(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcI s p b len ->owns b len/\w2n msg+176<=w2n b) ->
Y7 s bs tx msg fence first sel ->
Ygj sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (b=msg/\len=176))) ->
Ycp s bs tx msg fence first frames ->w2n bs<=w2n log ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/YnQ s frames b len).
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)
(owns&Own&Full)RT Clean Ends Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>(sel b len \/YnQ s frames b len) \/YnP ws item b len).
assert(Clear:forall q,List.In q inner ->Yav X q).
{ intros q I.
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[[Selected|W]|Curr].
{ destruct(Ends b len Selected)as[Old|[-> ->]].
2:{ pose proof(proj2(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)
fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
pose proof Lay as(_&_&_&_&_&Fm&Size&_).
unfold YU in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIt s hp q d size Rq Seg));lia. }
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yk2 s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIt s hp q d size Rq Seg));lia. }
assert(Base:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(Yqu s bs tx msg fence first sel(YnQ s frames)RT _).
refine(Yej s bs tx msg fence first _ _ Own _).
intros b len(p&r&I&Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len[Selected|(p&r&I&Rel)]c k Seg.
{ exact(Clean ws item Cache b len Selected c k Seg). }
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem YijH(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcI s p b len ->owns b len/\w2n msg+176<=w2n b) ->
Y7 s bs tx msg fence first sel ->
Ygj sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->
Ycp s bs tx msg fence first frames ->w2n bs<=w2n log ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/YnQ s frames b len).
Proof.
intros builder Head Own RT Clean Ends.
exact(YijG s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel
Head Own RT Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcc9.

Module QccA.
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
Import QDo QOu QT Qah QU QRn QeZ Qce QaJ QbF Qap QaF QaU QQ Qbm Qab QaE Qcg Qao QJ QaV Qac Qoy Qiu QN QGL QbEt Qa2 Qat.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section History.
Context {F:Type}(s:state 64 F)(watch:word 64)(P:state 64 F->Prop).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Below:w2n watch+8<=scratchStart.
Hypothesis Transfer:forall x y,Yle x y ->P x ->P y.
Let Step:=fun x=>P x/\memory x watch=memory s watch.
Lemma watch_move x y:Yle x y ->Step x ->Step y.
Proof.
intros A(I&W);split;[exact(Transfer x y A I)|].
exact(eq_trans(proj2(proj2(proj2 A))watch Below)W).
Qed.
Lemma YijI(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply watch_move;apply(YfgA x x y Eq);repeat split;intros;reflexivity.
Qed.
Definition YijJ main(start:state 64 F)lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.

Theorem YijK main(start t:state 64 F)lower ev rec:
mapped start ->Ya3 s ev rec ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->Step s ->YijJ main start lower ->
evaluate(YA,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,y) ->Yaf r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgRR h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _;exact(watch_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(YijI s h Eq Seed). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfax)by(right;now left).
set(Q:=fun y:state 64 F=>Step y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=Ya0 s(n2w op)).
pose proof(YiO main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(YijI x y SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(YuA op))h ->
Yl h=Yl s ->evaluate(Yh(YuA op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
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
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(proj2 Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
rewrite(f_equal(@memory 64 _)Fin:memory t=memory last).
exact(eq_trans(Words watch ltac:(lia))(proj2 Qz)).
Qed.
End History.
End QccA.

Module ReceiptHistoryRelocationStep.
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
Import QD6 QrX QwZ Qac Qag QaR Qaq Qbp QbXP QaC Qaz.
Open Scope N_scope.

 
Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:=
forall owns,Y7 x bs tx msg fence first owns ->
Y7 y bs tx msg fence first owns/\
forall b len,owns b len ->(w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b) ->
forall p,YB b len p ->memory y p=memory x p.

Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YR3 x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
Yl y=Yl x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first(f_equal(@Yy _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.

Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:
history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->
history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:=
covered_step s t tx msg/\history_relocation_step log s t bs tx msg fence first.

Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YMc s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.

Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:
history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YFU s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End ReceiptHistoryRelocationStep.

Module QccB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaA QgG Qbg QbXP QbXR Qtz QY QT QbLa QbLd Qb06 QU Qax QdI Qain QQ Qa8 Qdv Qe8 Qab QdW QGU Qaf Qao QacM QJ QbLb QeI Qag Qb9 QaI QTr QN Qaq Qas Qaz Qby QaQ QuD Qad Qa5 Qee Qam QlF QaW QB9 Qcp QCe Qb6 QiD QbHL QR1 QgD.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yuk:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yuk,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->Yga s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg/\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg/\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov&Rel);split.
- exact(YFU en s t tx msg Cov(YMc s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel(history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YMc en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\YbW s bs tx/\YbY s tx/\
(forall spec,List.In spec tx_rows ->YfW s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YB msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YzE s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(YhD s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YA6 s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydcc clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydk _(@YbQ F 10)p Good s t r
(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbQ F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcF s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YS9 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(YfuV en s p xs(YE bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yx row) ->
Ybe z hp row ->YaP z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yo z hp ->Yj z tx 24=Word(Yx row) ->
Ybe z hp row ->Ya z(strlit "key")key ->YaP z hp row/\
YJF(Yx row)(array_order(table_arrays_at row))
(YcZ(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row(Yx row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yo in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya7 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdcQ z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y0H en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YFU en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf5c z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I)W). }
exact(YgRD z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret
Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcF s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yuk z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YS9 en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym3 en z clear_storage Yuk
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfuN z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(Yjp z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YFU en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid z bs tx msg fence first base X Tables RX)as Group.
pose proof(YfgJ z t bs tx msg fence first O Group(or_introl Buffer)
(proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I(_&Bound)p0 W;apply Words;right;pose proof(proj2 Order);unfold YB in W;lia. }
apply(Y4R z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(YgRH z t bs pl rows n bo arr tx log builder msg fence first hp(YE bs)64
Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End QccB.

Module Q2B.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QCe Qb6 QY QT QFr QU QrX QaC QgO QQ QgD QQq QR1 Qab Qbs QJ QeI Qb9 QiD Qb2w QiX Q0j QaI QJI QTr Qaq Qas QaQ Qad Qee QlF QaW Qcp Qae.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.


Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YJ).
{ left;unfold base;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
split.
- apply(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YU4 s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I(L&_)p W.
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Yc0 s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YB in W;apply Write;lia.
Qed.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->
YMI z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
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
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yx row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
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
destruct Query as[Q|Q].
+destruct(Yf5c z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
+destruct(Yf5b false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End Q2B.

Module QccC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QaA QYh QCe Qb6 QY QT QSg QaC QgO QQ QgD QQq Qab Qbs QJ QeI Qb9 QiD Qb85 Qazx QaI QTr Qas QaQ Qad Qee QlF QaW Qcp.
Import ReceiptHistoryRelocationStep Q2B.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem history_relocation_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YW7 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yect clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&
hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yxi s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaP z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first
(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid z bs tx msg fence first base X Tables RX)as Group.
destruct(Yf2D z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row(Yx row)value O(fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post&Saved&_).
+intros _ h r H Bind ReadyR.
destruct Bind as((_&Cell) &_&_).
change(Yj z tx 32=Word(Yx r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Ya7 z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+split;[exact(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I)W).
Qed.
End QccC.

Module ReceiptHistoryCoveredDestroy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QbXS QbYX QbXP QY QT QbLd QaC QQ Qa8 QGU QeI Qac Qag QaI Qaz QbLi Qby QaQ Qee QlF QaW QB9 QKq QCe QbYY QYh QbYZ.
Import ReceiptHistoryRelocationStep QccB QccC.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).

Theorem history_covered_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfuj en t ret(proj1 Map)Run)
as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(YS9 en caller(YH5)(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym3 en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _(history_transfer_trans log caller z t bs tx msg fence first _
(history_transfer_trans log z last t bs tx msg fence first _(history_transfer_data log last t bs tx msg fence first(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(history_clear_prefix_effects en caller YH5(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(history_transfer_data log caller z bs tx msg fence first(f_equal(@Yy F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgUK en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End ReceiptHistoryCoveredDestroy.

Module QccD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbYa QbYb QbXP QY QT QbLe QU QaC QQ Qa8 Qab QGU QJ QeI Qac Qag Qeu QbLk QbLj QaI QJI QN Qas Qaz Qby QaQ Qad Qee QlF QaW QB9 QKq QCe QbYY QYh QbYZ.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q2B.
Open Scope N_scope.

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


Theorem history_covered_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YMI z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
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
destruct(Yfub en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(YgUS en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
(history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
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
End QccD.

Module ReceiptHistoryCoveredTransfer.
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

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Import Parameters.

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
End ReceiptHistoryCoveredTransfer.

Module QccE.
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
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QccE.

Module QccF.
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
End QccF.

Module QccG.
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
Import Qjl QaA QHK QeI QbYV Qb6 QYi QT QU Qan QgL QbT QwZ Qai QJ Qgr QcOc Qnx Qaa Qbj QaI QaR QN QG Qbp Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,YiDh s bs tx key ->Ya s(strlit "addr")key ->
(Yam s bs pl rows n bo arr tx log builder msg fence first/\YbW s bs tx) ->
forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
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
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yd5 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbYV.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM(proj2 Ix)Lo)|now left]. }
destruct(YfZ s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yam t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O bs s t).
{ refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\
Y7 u bs tx msg fence first O/\frozen O bs s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycl u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya1 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Yti u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key(YnC s en tx 8 20 key Fr TxKey)
(YnC s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)
as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End QccG.

Module QccH.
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

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem history_transfer_word_region(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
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
split;[unfold YB in Cell;lia|exists base,len;auto].
- intros u last rv Seen(Ready&Own&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->
Yow tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb9 en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New&_&Keep).
split;[exact New|split].
+intros X V;exact(proj1(Keep X(Own X V))).
+exact(eq_trans(proj2(Keep held(Own held Input))base len Region(conj LogEnd KeyEnd)watch Cell)Word).
Qed.

Theorem history_transfer_word(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n(YE bs)+64<=w2n base ->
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
End QccH.

Module QccI.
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
w2n log+YJ<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->
Step t/\Y7 t bs tx msg fence first X/\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low EndWatch.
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
D Pro RX Reg Cell Low ltac:(lia)EndWatch Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)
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
w2n log+YJ<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->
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
intros D boot main builder Work Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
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
(Ya1 x y _ _ _ _ _ eq_refl X Rt)Reg Cell Low EndWatch)as((Rnew&Pnew) &Rz&Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.

Theorem YijL input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Ya9 boot ws ->X base len ->YB base len watch ->
w2n log+YJ<=w2n base ->w2n watch+8<=w2n tx ->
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
intros D boot main builder Work Reg Cell Low EndWatch.
exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Reg Cell Low(or_introl EndWatch)).
Qed.
End QccI.

Module QccJ.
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
Import QjA QbXh QbVJ QbVD Qar QY QT QU QcA QZ QaC QQ QbP Qab Qao QJ QoY Qmc QN Qas Qa2 Qae QcX3 Qcbd QhH QbVx QaR QaA Q1X QiD QR1 Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Lemma YijM(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->
Step z/\forall base len watch,X base len ->YB base len watch ->memory z watch=memory x watch.
Proof.
intros M B At Here En Run Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc&High&Rs&Sep).
destruct(YiXy o bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run(conj Rs Pl))as((Rnew&Pnew) &_).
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

set(O:=fun b len=>X b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 y bs tx msg fence first O).
{ exact(Yqu y bs tx msg fence first X _(Yg7 x y bs tx msg fence first X eq_refl Rt)RM). }
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
- split.
+refine(Yd0 z bs tx msg fence first O X(fun _ _ H=>or_introl H)_).
exact(YgNe y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc(conj High(conj Rnew Sep))))).
- intros base len watch Held Cell.
exact(Yij2 y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO base len watch(or_introl Held)Cell).
Qed.
End Warm.
End QccJ.

Module QccK.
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
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\frozen X bs en z.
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
assert(Mid:C y/\frozen X bs en y).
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
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\frozen X bs x z.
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
End QccK.

Module QccL.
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
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\frozen X bs x z.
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
End QccL.

Module QccM.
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
Import QbXP QbYM Qbjy QDo Qb6 QdZ Qcv QY QT Qa3 QDa Qce QnZ Qap QfN QaF QaC QAA QQ Qih Qab Qbn Qao QJ QoY QcWz QeN Qkm QN Qaq Qas Qib Qa2 Qc0 QhR Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import QaR.
Lemma YijN {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret
(X:word 64->N->Prop) (watch:word 64):
Y7 x bs tx msg fence first X ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->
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
memory t watch=memory x watch.
Proof.
intros RT Low M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)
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

destruct RT as(ptr&old&fresh&warm&Now&_&_&_&TF&FM&MF&FH&_).
refine(Ygtn s y t ev tx msg hp watch tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.
End QccM.

Module QccN.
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
Import QjA QbYJ QDo QbYI QbkM QbXZ QbhQ QbhS Qef Qb6 QHg QbhY Qiz Qar QY QT Qah Qce Qan QnZ QaJ QfN QaF Qaj QcL4 QaC QQ Qa8 QbP Qab Qai QJ QcX0 QMb Qaa QmS QN Qaq QdF Qas Qa2 QG QccM QhH QbhZ QoY Qac Qao QaR Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YijO input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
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
forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rx&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yav(YcI s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcI s ev p len ->forall c sz,YZ item c sz ->YU p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb6 s x bs tx msg fence first).
{ refine(YgTw h x site args(fun u=>Yb6 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rtmp.
refine(YiS u w bs tx msg fence first owns(Pre owns Rtmp)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rtmp.
exact(proj1(Ygud input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJv input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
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
destruct(Yi33 input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YZN input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
split.
- split.
+exact(proj1(Ygpn s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call)Prev X R0).
+destruct(YiXu s h x z pl rows n bo arr log buf address(w2n tx)kb ws item inner ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev(conj Rs Pl)Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov
Dom Cells Hx At Here En Call)as((Rnew&Pnew) &_).
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(YijN s h x z ev rec tail bs tx msg fence first hp site args body ls rt v X watch Rx Low
Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call).
Qed.

Theorem YijP input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjH s bs tx msg fence first ev ->
Y7 s bs tx msg fence first X ->
(forall p len,YcI s ev p len ->X p len) ->
w2n watch+8<=w2n tx ->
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
lreach opcode h site x ->YN site(strlit "htab_set")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low.
exact(YijO input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl(or_introl Low)).
Qed.
End QccN.

Module QccO.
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
Import QjA QDo QbYI QbkM QbXZ QbhQ Qef Qb6 QHg Qiz Qar QY QT Qah Qce Qan QnZ QaJ QfN QaF Qaj QaC QQ Qa8 QbP Qab Qai QJ QoY QMb QcX5 Qaa QN Qaq QdF Qas Qa2 QG QcX6 QhH QbWT QbkN QbhY Qac Qao QaR Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YijQ input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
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
forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yav(YcI s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcI s ev p len ->forall c sz,YZ item c sz ->YU p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
destruct(YiY3 input ctxt initial k address(w2n tx)kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here(conj Rs Pl)En Call Bound)as((Rnew&Pnew) &_).
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJv input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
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

pose proof(Ygud input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCw h x site args At Here))as Rel.

pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Yb6 s y bs tx msg fence first).
{ intros owns RT;exact(Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns RT))). }
split.
- split.
+exact(Ygpk input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Visit Fr Ex Packet Res Header Pre Call X R0).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- destruct Rt as(hp&os&fs&ws0&Ptr&_&Max&_&Tx&Fm&Mf&Fh&_).
refine(YYS input ctxt initial k y z ev hp v watch D M0 Visit Fr Ex Ptr Max ltac:(lia)_ Call).
refine(Ygue s y ev rec l watch Packet Fr Slot Header _ _).
+change(w2n hp<=scratchStart)in Max;lia.
+intros data cap Data Size Small Heap;left;destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia.
Qed.

Theorem YijR input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjH s bs tx msg fence first ev ->
Y7 s bs tx msg fence first X ->
(forall p len,YcI s ev p len ->X p len) ->
w2n watch+8<=w2n tx ->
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
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low.
exact(YijQ input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl(or_introl Low)).
Qed.
End QccO.

Module QccP.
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
X base len ->YB base len watch ->w2n log+YJ<=w2n base ->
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
intros D boot main builder Cache Reg Cell Low Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here(Old&Word)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:Qxe.tracked X bs watch)by(split;[unfold YB in Cell;lia|exists base,len;auto]).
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
D Cache Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(YijQ input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(YijO input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End QccP.

Module QccQ.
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
Import QjA Qef QHg Qar Qb8 Qkv Qfb Qet QaJ QbY QbM Qaj QaC QjT Qrk QQ QbP Qab Qai QJ Qfy Qm7 Qcc9 QccP QccA QlZ QHC Qia QyB QhH Qvu QeN QaR QN Qaq QdF QG Qad.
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
sel base len ->YB base len watch ->w2n log+YJ<=w2n base ->
memory t watch=memory s watch.
Proof.
intros D start builder frames U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal
(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &
_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Stack Owner Head RT Clean Ends Reg Cell LowBase.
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
D Work(or_introl Reg)Cell LowBase Log(proj1 Seed)_ EndWatch Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
intros p size Rel;right;exists ev,rec;split;[now left|exact Rel].
Qed.
End QccQ.

Module QccR.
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
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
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
End QccR.

Module QccS.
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
Import QaA Qgd Qto Qef Qfn Qar QdC QdV Qb3 Qet Qbe QbY QaF QbM QwN Qa4 QaL QbP QjZ Qkz Qai Qcu QqG Qcg QJ Qac Qag Qm7 QfT QccQ QccR QlD Qmq Qjf Qiv Q0o QlZ Qmh Qie Qia Qj1 QkC QcJ QiI Qaa QN Qaq Qas QG Qaz Qad QnI Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye3 dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>
exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
Yqw x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->
forall a,YB b len a ->memory y a=memory x a).

Theorem history_destruct_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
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
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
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
(Yt8 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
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
End QccS.

Module QccT.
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
Import Qbr9 QbvZ QY QT QU QeZ Qfb Qet QaJ QZ QbF Qap QfN QbY QaF Qf5 QQ Qbm QsJ QwG QaE Q5f QJ Qac QcQu QlZ Qa9S Qkm Qiu QN QGL Qat Qgy Qad Qae Qa6 Qoy QbT.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YijS op(a out:S)ev rec lower watch:
List.In op[240;241;242;244;245;250] ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n watch+8<=scratchStart ->
evaluate(YA,a)=(None,out) ->lower<=clock out ->
(forall x y r,reached YA a(Yh(Yaz op))x ->
Yl x=Yl a ->evaluate(Yh(Yaz op),x)=(Some(panSem.Return r),y) ->
lower<=clock y ->memory y watch=memory a watch) ->
(forall x y exn,reached YA a(Yh(Yaz op))x ->
Yl x=Yl a ->evaluate(Yh(Yaz op),x)=(Some(Exception(strlit "EvmErr")exn),y) ->
lower<=clock y ->YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
Ybh y/\memory y watch=memory a watch) ->
memory out watch=memory a watch.
Proof.
intros Kind Fetch M Fe Gap Low Below Call Cut Success Failed.
set(en:=Ya0 a(n2w op)).
pose proof(YiO YA a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMV op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNM op Valid))as Fn.
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Yzw YA a en z op _ _ rv(Y8P op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x&y&val&Visit&Eq&Eval&Fin).
change(memory(Yl z)watch=memory a watch).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(Yzv YA a en z op _ _ exn(Y8P op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YF(Yl z)ev/\
FLOOKUP(globals(Yl z))(strlit "cur_cont")=Some(ValWord rec) /\
Ybh(Yl z) /\memory(Yl z)watch=memory a watch).
{ rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez&Cz&Bz&Keep).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(_&Words).
rewrite(f_equal(@memory 64 _)End:memory out=memory u).
exact(eq_trans(Words watch ltac:(lia))Keep).
Qed.
End QccT.

Module QccU.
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
w2n q+8<=scratchStart ->read_watch s bs tx msg fence first q s ->
let Layout:=read_watch s bs tx msg fence first q in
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
{ intros x z D0 Lx;exact(watch_operand s bs tx msg fence first q x z Below(proj1 D0)Lx). }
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
(watch_frame s bs tx msg fence first q s h Eq Init))
(conj(Yen s h ev MG Buf)Ah)).
Qed.
End QccU.

Module QccV.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Lemma launch_warm_watch(o x z:S)q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
mapped x ->YH ev ->
YfR x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YE1(set_locals ls(dec_clock x))ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
read_watch o bs tx msg fence first q x ->read_watch o bs tx msg fence first q z.
Proof.
intros Mx Fr Px(addr&Key&Rel)Enter Run Flow Old.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y18 y z ex(proj1 Mx)Run). }
pose proof(YnL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame o bs tx msg fence first q x y eq_refl Old)as(Eq&X&Rt&LowQ&base&len&Held&Cell).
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
End QccV.

Module QccW.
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
Import Qjl QwP QaA QjA QbXj Qc1F Qb6 Qar QT QU QbHN Qan Qaj QO4 QOs QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qcbe Qcbf Qaa QaI QaR QN QG Qaz Qam Qxe.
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
forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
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
assert(Watch:frozen O bs s t).
{ destruct(YfZ s bs tx key(proj2(proj2 Ix))Query)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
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
forall origin addr,w2n(YE bs)+64<=w2n addr ->
read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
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
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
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
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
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
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End QccW.

Module QccX.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QY QRP QaU QVp Q0U QcOw Qf5 QxQ Qxg QbU QjE Qao QpW.
Lemma external_site_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
w2n(YE bs)+64<=w2n watch ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup)Above Old.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(history_ext_lookup input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run o watch Above(watch_frame o bs tx msg fence first watch x en eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End QccX.

Module QccY.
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
Local Opaque evaluate Yi guestAst.

 
Lemma price_watch {F}(s t o:state 64 F)ret bs tx msg fence first q:
mapped s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Y8 z/\read_watch o bs tx msg fence first q z) ->
read_watch o bs tx msg fence first q t.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y8 z/\read_watch o bs tx msg fence first q z).
refine(proj2(Y1A s t ret P M Run _(fun x H=>proj1 H)_ Code)).
- intros x y G D B(A&Eq&owns&R&Tr).
split.
+unfold Y8,YaL in*;rewrite(f_equal snd G:globals y=globals x);exact A.
+split;[now rewrite(f_equal fst G:memory y=memory x)|].
exists owns;exact(conj(YR3 x y bs tx msg fence first owns R G D B)Tr).
- intros x y(hp&stop&Frame&Keys&_)
((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) &Eq&owns&R&Tr).
pose proof(tracked_below x bs tx msg fence first owns hp q R(table_heap_before _ _ _ _ Frame)Tr)as Fit.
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
End QccY.

Module QccZ.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QbU QjE Qbr QxQ Qf5 QbcO Q0U QcPJ QcOw.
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
w2n(YE bs)+64<=w2n watch ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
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
refine(price_watch en z o rv bs tx msg fence first watch Mx Run _).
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
(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
Qed.
End QccZ.

Module Qcca.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QKx Qb8 QY QT Qkd Q8U Qb3 QaJ QZ Qap QAX Qf5 QbM Qaj QaC QcM6 Qbq Qrk QpW QQ QbT Qab Qai QJ Qac Qag QcRd QcRe QcRh QcRj Qk5 Qaa QaI QN QG Qaz QEw QPu QiE Qav Qsz Q8u QccU QccV Qcbe QccX QccZ.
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
w2n watch+8<=scratchStart ->w2n(YE bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->
forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre r,evaluate(YdK(Yh(Yaz op)),h)=(r,pre) ->
YaW r ->read_watch a bs tx msg fence first watch pre.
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
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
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
End Qcca.
