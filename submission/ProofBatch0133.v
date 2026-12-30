From Candidate Require Import ProofBatch0001 ProofBatch0128 ProofBatch0065 ProofBatch0047 ProofBatch0132 ProofBatch0036 ProofBatch0126 ProofBatch0094 ProofBatch0098 ProofBatch0080 ProofBatch0096 ProofBatch0095 ProofBatch0058 ProofBatch0054 ProofBatch0092 ProofBatch0057 ProofBatch0009 ProofBatch0000 ProofBatch0121 ProofBatch0066 ProofBatch0081 ProofBatch0035 ProofBatch0016 ProofBatch0004 ProofBatch0022 ProofBatch0062 ProofBatch0027 ProofBatch0089 ProofBatch0045 ProofBatch0046 ProofBatch0023 ProofBatch0042 ProofBatch0077 ProofBatch0085 ProofBatch0024 ProofBatch0014 ProofBatch0005 ProofBatch0124 ProofBatch0019 ProofBatch0015 ProofBatch0013 ProofBatch0127 ProofBatch0075 ProofBatch0099 ProofBatch0084 ProofBatch0070 ProofBatch0018 ProofBatch0131 ProofBatch0076 ProofBatch0129 ProofBatch0043 ProofBatch0067 ProofBatch0052 ProofBatch0056 ProofBatch0091 ProofBatch0093 ProofBatch0120 ProofBatch0088 ProofBatch0071 ProofBatch0037 ProofBatch0086 ProofBatch0060 ProofBatch0059 ProofBatch0103 ProofBatch0108 ProofBatch0097 ProofBatch0083 ProofBatch0123 ProofBatch0041 ProofBatch0012 ProofBatch0026 ProofBatch0030 ProofBatch0063 ProofBatch0078 ProofBatch0055 ProofBatch0007 ProofBatch0110 ProofBatch0122 ProofBatch0109 ProofBatch0064 ProofBatch0044 ProofBatch0079 ProofBatch0082 ProofBatch0006 ProofBatch0074 ProofBatch0073 ProofBatch0130 ProofBatch0072 ProofBatch0100 ProofBatch0011 ProofBatch0051 ProofBatch0033 ProofBatch0102 ProofBatch0069 ProofBatch0053 ProofBatch0119 ProofBatch0107 ProofBatch0105 ProofBatch0090 ProofBatch0028 ProofBatch0114 ProofBatch0112 ProofBatch0101 ProofBatch0068 ProofBatch0020 ProofBatch0087 ProofBatch0034 ProofBatch0003 ProofBatch0118 ProofBatch0115 ProofBatch0104 ProofBatch0125 ProofBatch0111 ProofBatch0061 ProofBatch0039 ProofBatch0038.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Stdlib Require List.

Module QbK3.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YkEe input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yab h ev ->Y7 h ->Y7 s ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
G z) ->
forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Yi7 op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y5H input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YkEg cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap
(Yei s h ev rec(f_equal(@Yx _)Eq)Ex)Buf Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Reg Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YbMY s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup & Key).
split.
2:{ exact(YgKf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_ & _ & _ & _ & R).
exact(Yfyb cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydv YhZ f=true /\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(Ybed input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)
as(((Sz & _) & Bz) & Keep).
enough(Result:Yb1 x z bs tx msg fence first /\Layout z /\G z).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YpL h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
enough(Index:YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YhRH cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res & Post).
exact(conj Res(conj Post(Wr f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz Index))). }
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(YsK s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(YdN(Yh f0))h site x)in At.
rewrite <-Lf in At,Root,Cbk.
refine(YajE input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QbK3.

Module QdIf.
Import Qc7P Qah1 Qah0.
Import QbD9 QbK2 Qbsi QbK3 Qu5 QdI QdZ QbC QaA.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb Qatm QUK QauI QH1 QanJ Qpd QayC QXl Qadb QSQ Qawv Qb8 Qap Qask QEI Qamd QcO Qan0 Qbn0 Qa3j QbiA QkZ Qy8 QKi Qact.
Import Qet.
Import QcMK.
Import Qkh Q7M QyJ QeD Qb9 QR9 Qas Qxq Qcj QY QT Qkb Qax QeJ Qan QaK QZ QbV QCX Qcc Qbu Qgx QbQ QaD QaV Qte QWe QpV QQ QbZ QjR QbS Qab Q5G Q2s Qadc Qai Qao QJ Qbv Qac Qag QaeV Qad8 Qahv Q9Z QKD Qiv Qaa QaG QN QG Qad QS2 Qjh Qaw Qae.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YkDV input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
Ygo start Yz s ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yab s ev ->Y7 h ->Y7 s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(Yey op)h site x ->YJ site f args ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
G z) ->
forall pre result,evaluate(Yey op,h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
pose proof Origin as(out & O & Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+YH<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(YkD1 cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Reg Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- destruct(Ybb3 cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap BL After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind))as(R & Q & _).
refine(conj R(conj Q _)).
refine(YgQK cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _ f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz(Index Kind)).
refine(YgJD bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(YgJK bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
- assert(Cases:f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive")by(clear -Names Other;tauto).
pose proof(Wr site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz)as Next.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+ destruct(YdKP cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Old)as(R & Q & _);exact(conj R(conj Q Next)).
+ pose proof(YPA input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YdKO cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old)as(R & Q & _);exact(conj R(conj Q Next)).
Qed.
End TrackCache.
End QdIf.

Module QdIg.
Import Qan Qvr.
Import QTN Qb46 QafT Qaz QhC.
Import Qa5Z QbUg Qbn2 QaCS QdI QcU QcC Qu5 QbC QaA QdZ.
Import Qb45 Qbsi QaEM QbKX QarY QaJp QmO Ql0 QWe QaK Qgx Qad Qiv Qaq Qah Qew QbM Qcm QaR Qar.
Import QZj QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QhC QyJ QJ3 QeD Qb9 QR9 Qas Qxq Qcj QT Qm7 Qb8 QaK Qap QaE Qgx QbQ Qaj QaD Qhk QaV Qte QsK QQ Qsk Qn5 Qab Q5G QaeA Q3P Qai Qao QJ Qcn Qac Qsv Q0T Qaic Qiv Qnu Qaa QaG QN QG Qam Qjh Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.


Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YkD2 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
sender_site site=true ->YJ site(strlit "get_account")args ->
forall x p ls rt r z,reached(Yey op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
G x ->G z.
Proof.
intros D start builder Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl(out & Init & Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G(Reg & Covered).
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Regions).
destruct(YrB a u e x z YbU _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
assert(Ev:YD e ev)by(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(YaRB op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix(YKb op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a x addr Regions Key)))as(key & Key & Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Visit.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Ken:Ycv bs tx msg fence first en key).
{ destruct Key as[K|K];[now left|right].
exact(Yb2 x en bs tx msg fence first key(Ya1 x en _ _ _ _ _ eq_refl)K). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
+ refine(YdQ5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)en z rv key _ Run Lz Arg Ken Re).
exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Lz(proj1 Lay)key(YvE bs tx msg fence first en key Ken(proj2(proj2 Ien)))Arg Ien owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)sel en z Mx(Ym8 _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
* intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yarg en z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yh guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
* intros b len O L _ addr Cell;apply Frozen;split;[unfold YA in Cell;lia|exists b,len;exact(conj(Sub b len O)Cell)].
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yhw(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QdIg.

Module Qc7Q.
Import Qag.
Import QcC QaG.
Import Qb40 QbXX Qcf QnF Qap Qac Qaq.
Import QccN QaJp QmO QaCS QdI QcU QaA QbC Qcm Qew Qah QbM Qad Qnl QaDn Qu5 QdZ Qaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe QjY QaCM Qbdq Qiw Qas QT QU Qan QaK QZ Qaj QaD Qhk QQ QbZ QbS Qab Qai Qao QJ Qcn Qsv QSZ Qaa QN Qa3 QG Qae.
Import Qai2 Q90 Qiv Qw4 QaR Qvr.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YgQF input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygo start main sys ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
YG ev ->Ya0 en ev rec ->G en ->R en ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\G z /\R z /\Ya0 z ev rec.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode G R(out & Init & Origin)Nib Sp Pl Bounds Gap Room Sub Fr Stack Reg Rx Live Run.
destruct(history_alive_bundle input ctxt s0 k sys en z o ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X
D Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run)as(Post & Keep).
split;[exact Post|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya4 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof Bounds as(_ & JB & BA & AT & AF).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(YdQ4 input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Origin At)))
(Yn _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_introl(or_intror Mode)) (proj1 Gx)(proj2 Gx)). }
pose proof(YcZN input ctxt s0 k x y target _ lower bs pl rows n bo arr tx log builder msg fence first ev rec
D M0(Yn _ _ _ _ _ _ Sys At) (proj1 I)Kp eq_refl Fr(YhF en x ev rec eq_refl Stack)
U P B ltac:(lia))as Sy.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Exit.
assert(Same:Yl z=Yl last)by(subst z;reflexivity).
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top & _ & _ & _ & H & _).
split.
- apply(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(YadO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top
My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+ intros;now rewrite Dg.
+ intros q _;exact(f_equal(fun g=>fst g q)Data).
- split;[|exact(YhF y z ev rec(eq_trans(f_equal(@Yx _)Same)Data)Sy)].
apply(Ym8 _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm & _ & Bt & _).
refine(YLf dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+ intros h H0.
pose proof(proj1(proj1 Gx))as(hp & os & fs & wm & Ptr & _ & Max & _).
change(Yo x h)in H0;unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(Yhk(Yh guestFn_get_account_optional)x y(w2n hp)_(proj1 M)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q & Q & Span).
exists q;split;[unfold Yo;now rewrite Dg|exact(proj1 Span)].
+ rewrite Dg;refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+ rewrite Dg;refine(Yao(Yae false)YgW _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+ intros base len Own High _ watch Cell;rewrite <-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);apply Keep;split;[unfold YA in Cell;lia|exists base,len;auto].
Qed.

Theorem YkDj input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygo start main sys ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
C x ->G x ->R x ->Ya0 x ev rec ->C z /\G z /\R z /\Ya0 z ev rec.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run G R Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YgQF input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X cell dir floor packet stop owns ev rec
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout
(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit)Out Nib Sp Pl Bounds Gap Room Sub Fr(YhF x y ev rec eq_refl Stack)
(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(Ym8 _ _ _ _ x y eq_refl Covered)
(YCr x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End Qc7Q.

Module QdIh.
Import Qc7Q QfR Qcf QpV.
Import Qan Qvr.
Import QTN Qb46 QafT Qaz QhC.
Import Qa5Z QbUg Qbn2 QaCS QdI QcU QcC Qu5 QbC QaA QdZ.
Import Qb45 Qbsi QaEM QbKX QarY QaJp QmO Ql0 QWe QaK Qgx Qad Qiv Qaq Qah Qew QbM Qcm QaR Qar.
Import QZj QdM.
Import asm.
Import QZj QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QyJ Qb9 Qas Qxq Qcj QT Qpd Qkb Qm7 QSQ Qb8 QaK QZ Qap QCX Qgx QaD QaV QvG Qte QsK QQ QbZ Qab Qaez Qai Qaf Qao QJ Qcn Qac Qag Qaji Qai2 Qof Qiv Qaa QN QG Qam QS2 Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YkDW input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey 241)e P ->
YJ site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(Yey 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
rjbL x ev rec x ->
(forall b len,sel b len ->X b len) ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->

let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
G x ->G fin.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Bx Incl Origin Nib Sp Pl Bounds KeyGap Room Cover G(Reg & Covered).
destruct(YrB a u e x fin YbU _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yaxe input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVs
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(YalZ _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfh z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YVW 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Pin.
assert(Small:YiP inner bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct(proj1(Y4H bs pl rows n bo arr tx log buf msg fence first ws kb X cacheTag inner Pin))
as(Rt & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).
split;[exact(Yd8 inner bs tx msg fence first sel X Rt Incl)|].
exists item,address,items;refine(conj Place(conj Gap0(conj Loc(conj _(conj Rows _))))).
- intros b len H;exact(High b len(Incl b len H)).
- intros q I b n0 c sz O;apply(Sep q I b n0 c sz).
destruct O as[O|O];[left;exact(Incl b n0 O)|now right]. }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x inner eq_refl Reg)as Re.
destruct(YgQF input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf msg fence first _ ws sel cell dir floor packet stop owns ev rec
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range Origin Nib Sp Pl Bounds ltac:(lia)Room Cover Fe
(YhF x inner ev rec eq_refl(proj1(proj1(proj1 Bx))))Re(Ym8 _ _ _ _ x inner eq_refl Covered)
Small Run)as(_ & Post & Read & _).
exact(conj Post Read).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QdIh.

Module QbPT.
Import QdIf QdIg QdIh.
Import Qc7P Qah1 Qah0.
Import QbD9 QbK2 Qbsi QbK3 Qu5 QdI QdZ QbC QaA.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb Qatm QUK QauI QH1 QanJ Qpd QayC QXl Qadb QSQ Qawv Qb8 Qap Qask QEI Qamd QcO Qan0 Qbn0 Qa3j QbiA QkZ Qy8 QKi Qact.
Import Qet.
Import QcMK.
Import Qkh Q7M QyJ QeD Qb9 QR9 Qas Qxq Qcj QY QT Qkb Qax QeJ Qan QaK QZ QbV QCX Qcc Qbu Qgx QbQ QaD QaV Qte QWe QpV QQ QbZ QjR QbS Qab Q5G Q2s Qadc Qai Qao QJ Qbv Qac Qag QaeV Qad8 Qahv Q9Z QKD Qiv Qaa QaG QN QG Qad QS2 Qjh Qaw Qae.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YeYZ input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
Ygo start Yz s ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yab s ev ->Y7 h ->Y7 s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
(forall b len,sel b len ->X b len) ->
forall pre result,evaluate(Yey op,h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ InX.
pose proof Origin as(out & O & Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+YH<=w2n tx)by lia.
refine(YkDV cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+ exact(YkD2 input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns sel
D BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Origin Nib Sp Pl Bounds KeyGap Room Cover Incl Reg).
+ pose proof(YPA input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
exact(YkDW cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet stop owns sel
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old Bx InX Origin Nib Sp Pl Bounds KeyGap Room Cover Reg).
Qed.
End TrackCache.
End QbPT.

Module Qb5a.
Import Qab.
Import QaEM QbTD QaEJ QY Qcf.
Import QdM Qv1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpD QbwN QXH QaeS Q8v QaEf Qa4m Qxq QT Qfq Qb8 QaK Qap Qbu QaE QWz QaD QaV Qbr QpV QaM QQ QbZ Qai QcO QJ Qac Qag Qof Qiv Qaa QN QG Qj3 Qaw Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma YkDY input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Reg x in
(forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre) ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->rjbL h ev rec pre ->Layout pre ->Reg mid /\Yce mid) ->
Reg t /\Yce t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->Yrj pre t ev ->
Reg t /\Yce t).
{ intros pre Mp((Ex & _) & _) (L & Snap)Tail.
destruct(YjR pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:Ykc pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
destruct(Yc4W pre t Path)as(Dom & Byte & Keys).
split;[|exists ev,rec;auto].
exact(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys(YaJZ pre t Path)Snap). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & L).
destruct(Reject t(YP _ _ _ _ Early Mh)LiveP L(YWC t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & L).
destruct(classic(Yrj pre t ev))as[Tail|No].
{ destruct(Reject pre(YP _ _ _ _ Run Mh)LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybm,en))as[res z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(YaVG f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Post & child & cr & F & Floor & Fit & Stack).
split.
- refine(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t
(YP _ _ _ _ Call(path_mapped _ _ _ _ Mh Reach))_ Post).
exact(conj(f_equal(@globals 64 _)Back)(conj(f_equal(@memaddrs 64 _)Back)(conj(f_equal(@be 64 _)Back)
(fun a _=>f_equal(fun x=>memory x a)Back)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(YhF mid t child cr(f_equal(@Yx _)Back)Stack)))).
Qed.
End Loss.
End TrackCache.
End Qb5a.

Module QbK4.
Import QcC.
Import QdY Qhk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QeD Qcj QT Qb8 Qan QaK Qap Qgx QbQ Qaj Qte QQ Qab Q3P Qb4F Qai QJ Qac Qaw8 Qaa QaG QN QG Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YeY7 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->

forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->Yau pre ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YaQJ h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YdKV input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells & Reg) & (R & _ & Reads) & Journal).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Time bs tx Bs Ts)as(Order & Linked & _).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first)
by exact(conj R(conj Reads(conj Order Linked))).
destruct(YKb 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QbK4.

Module QbZt.
Import QbD9 QbK2 Qbsi QbK3 Qu5 QdI QdZ QbC QaA.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YkEf input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
Ygo start Yz s ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yab h ev ->Y7 h ->Y7 s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out & O & Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+YH<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(YkEe cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 _).
refine(YgQK cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _).
refine(YgJD bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(YgJK bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
Qed.
End TrackCache.
End QbZt.

Module QdIi.
Import QbA.
Import Qaa.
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
Import QaVl QRE Q5W QaIQ QaMZ QY QT Qa2 Qb8 QcK QcW QZ QbF Qap QaE QR8 QsY Qzh QQ QiP QgB QoL Qab QkT QJ Qac Qag QB6 QiX Qj4 QN Qj3 QPe Qaw.
Import Qcc QbS Qjp Qia Qbh.
Import QaYT QbjP QaL QIK.
Import QVc Qov.
Import QaIN QTX QyW Qdd Qah Qbo Qbg Qad.
Import QxG Qko Qj7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaG0 QMG Qb9R Qcf QbK QcO QdX QG.

Lemma YkmV input ctxt s0 k(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->message_site s t ev rec ->
Yce t.
Proof.
intros D Root Ms Ga Fr0 Gap0((Ev & Old & Emp0 & _) & _)
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len).
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(At:reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)entry)
by exact(Yn _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya0 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(YaC0 opened entry child Placed).
+ intros a(i & I & ->);apply Above.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite Gentry;exists f,top;auto. }
assert(Q:YiL entry(Y8(memory entry)child 112)).
{ pose proof(Ybo entry child 112)as L;rewrite Ptr in L;injection L as E;rewrite <-E.
exact(YalH site entry msg(w2n msg)Room(N.le_refl _)(Yzc site entry Msite Men)HighCell Qt). }
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(YhF final t child cr Final
(YdAT input ctxt s0 k entry final child cr out D At Men Ready Fr Gap Q Body)).
Qed.
End QdIi.

Module QbZu.
Import QdIi Qb48 QaEM QcO QaA Qas QDP Qah Qew QbM Qao QfE QcA Qau.
Import Qv1 QdM.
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
Import alignment.
Import Parameters.
Import QaG0 QaVl Q5W QbKn QbzH QbGW QT Qb8 Qan Qap Qbg Qcc Qgx Qaj QaD QpV QQ QbS Qbp Qab QoB QJ Qag Qiv Qsh QkZ Qaa QN QG Qj3 Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkEd input ctxt s0 k op(h pre en mid:S)ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh(Yaz op))h ->
(op=244 \/op=250) ->
evaluate(YdN(Yh(Yaz op)),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh(Yaz op))h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->YG ev ->w2n rec+104<=w2n ev ->Yn5 en ev rec ->
YaK en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
w2n YF<=w2n ws ->w2n bs<=w2n arr+128 ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Yds cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let Reg:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
Reg pre ->Reg mid /\Yce mid.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack & _) & _ & Arena)Fr Sep Log Cs N Front Low Sub LayoutPre Reg Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:Y7 en).
{ unfold Y7,YaL;rewrite <-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YaTW en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ycw5 en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_ & q & address & items & (_ & Cache) & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:Yo en top)by(unfold Yo;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as At.
split.
2:{ exact(YkmV input ctxt s0 k en mid ev rec D At Men Aen Fr Sep St Push). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
assert(Range:Yf4 en).
{ destruct Aen as(p & fp & sp & (H & _) & B & L & _ & _ & _ & A & _).
exists p;exact(conj H(conj B(conj L A))). }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(Ybm,en)At eq_refl _ _ Launch Logic.I(N.le_0_l _)Range)as(stop & Hz & _ & Lim & Al).
pose proof(Ybo6 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ycee input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
destruct LayoutPre as(_ & item & ad & inner & (Placed & Cache0) & _).
destruct(YkR pre ws bs item(proj1 Cache0)Placed)as(_ & Bound).
refine(YdRb pre mid bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes top stop sel
(YP _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Sub Low Htop Init Hz Al
(conj Growth Lim)_ Dom Byte _).
- intros name[<-|[<-|[<-|[<-|[]]]]];rewrite(f_equal snd Data:globals pre=globals en).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ refine(Yao(strlit "bal_accounts")YgW _(Ybm,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(Ybm,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
- intros a Above Below;apply Mem;lia.
Qed.
End TrackCache.
End QbZu.

Module QbZv.
Import QaEM QbTD QaEJ QY Qcf.
Import Qv1 QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QXH QaeS QaEf Qbcd Qa4m QT Qfq Qb8 QaK Qap QaE QCD QWz QaD QbK QaV Q4k Qbr QpV QaM QQ QbZ QjR Qab Qai QcO QoB QJ Qac Qag Qof Qiv QkZ Qaa QN QG Qj3 Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma YkEa input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Reg x in
(forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\Yj pre ev 88=Yj h ev 88) ->
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->Layout pre ->Yj pre ev 88=Yj h ev 88 ->
(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Reg mid /\Yce mid) ->
Reg t /\Yce t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->Yrj pre t ev ->
Reg t /\Yce t).
{ intros pre Mp((Ex & _) & _) (L & Snap)Tail.
destruct(YjR pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:Ykc pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
destruct(Yc4W pre t Path)as(Dom & Byte & Keys).
split;[|exists ev,rec;auto].
exact(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys(YaJZ pre t Path)Snap). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & (Pin & Rpre) & Log).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP(conj Pin Rpre)Log(ex_intro _ _ eq_refl) (One eq_refl))as(Post & child & cr & F & Floor & Fit & Stack).
pose proof(One eq_refl)as Final.
split.
- refine(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t
(YP _ _ _ _ E(path_mapped _ _ _ _ Mh R))_ Post).
exact(conj(f_equal(@globals 64 _)Final)(conj(f_equal(@memaddrs 64 _)Final)(conj(f_equal(@be 64 _)Final)
(fun a _=>f_equal(fun x=>memory x a)Final)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(YhF mid t child cr(f_equal(@Yx _)Final)Stack)))). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre(YP _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (YaY2 h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & (Pin & Rpre) & Log);exact(Reject t(YP _ _ _ _ Early Mh)LiveP(conj Pin Rpre)(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & (Pin & Rpre) & Log).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre(YP _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (Ybar h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End QbZv.

Module QdIj.
Import Qcmb Qcf.
Import QccO.
Import QdY.
Import Qj9 QeD Qbix.
Import Qan Qad.
Import QaA QbC.
Import Qb47 QaEM QmO QaCS QdI Qu5 QdZ Qh5 QaR.
Import QdM Qv1.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaDC QK8 Qap4 QaL0 QAZ Qsb QvG QaVw QauM QaSJ Q8V Qa5U QaTX.
Import QzY QSu QV3 QS8 QSv QVv Quw QeH QY Qgg Qah Qdd QU QMa Qcr Qc5 QbF Qap QC6 Qaf QBe QTf QIs QWM QWP QIz QkW QQG QaT.
Import QccP Qb49 QccQ Qb44 QDP QaVl QayA Qb9 QE0 QyV.
Import QIQ QMx Qa62 Qax5 Qj7 Qan QZ QbK QaW Qag Qof QWN QbZi QWO QWC Qw4 Qsh.
Import QPb.
Import QbPT Qb5a QbK4 Qbu Qxq.
Import QhC QyJ QST QR1 QeD Qas Qkg Qcj QT QeJ QaK Qbg Qcc QaE Qgx QbQ QaD QaV Qte QQ QbZ QbS Qab Qai QcO QJ Qac QVW Qxi QKD QUe Qiv Qaa QaG QmP QN QdY QG Qj3 Qad Qbl Qjh Qaw Qae.
Import Q5W.
Import QbZt QbZu QbZv Qia Qjp.
Import QbD9 QbK2 Qbsi QbK3 Qu5 QdI QdZ QbC QaA.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.


Import Qni QiP QakG.
Local Example YeMw:forallb(fun key=>forallb(Qah.entry_ok key YagP)(functions guestAst) &&
Qah.keeps_key key YagP(Yh guestFn_frame_open))(strlit "ws"::Yie)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YkC2 sel ws kb input ctxt s0 k lower(a u z last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop)m v ca sender(sp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
Ygo start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbH bs tx log bo arr floor ->
w2n YF<=w2n ws ->Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
YG ev ->w2n rec+104<=w2n ev ->
let Q:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
reached Yz a YfJ z ->
YVe z ev rec m(n2w 2) ->YiE z(strlit "csnap"::Yfw) ->
Y7 z ->qbb e ev rec z ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->
Yj z m 32=panSem.Word ca ->Yb4 z bs tx msg fence first ca ->
Yj z m 16=panSem.Word sender ->Ycv bs tx msg fence first z sender ->
w2n m+176<=w2n sp ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->
Q z ->evaluate(YfJ,z)=(Some(panSem.Return v),last) ->Q last /\Yce last.
Proof.
intros D boot builder base U P Nib Sp Pl(o & Out & Origin)DRun Time J0 Bounds Front Seed Incl RoomP Cover Fr Sep Q
Reach(_ & Ez & Cz & Cm & Kind)Sc Arena Bank Tbl Target K From Sender Room Ptr Held Eval.
pose proof(Yn _ _ _ _ _ _ Out Origin)as Site.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YeK z ev rec(proj1(proj1 Bank)))as(top & H & Bound0 & Cap).
rewrite Ptr in H;injection H as <-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ybp0 Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & Other & Call & End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ync z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender
(YeA z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ At DRun Call)).

destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbN _ _ _ _ At);symmetry;exact(YbN _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).

assert(Keys:forall key,List.In key(strlit "ws"::Yie) ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YeMw key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;split;reflexivity).
pose proof(path_mapped _ _ _ _ M Entry)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Entry(or_introl eq_refl))as Em.
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
split.
2:{ assert(St:Ya0 entry child cr).
{ refine(YfK8 op opened entry ev rec m child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)_ _ _ Bound Msg Tag Open G Act C Other Fc Em).
- unfold YD;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge. }
exists child,cr;refine(conj Fc(conj Bottom(conj Gap _))).
exact(YhF final last child cr End
(YgAT input ctxt s0 k lower entry final child cr out m D M Entry Mi St Fc Gap Bottom Link Mode U P TimeE Call)). }
assert(Started:Q final).
2:{ refine(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP final last
(YP _ _ _ _ Call Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dl(eq_sym(eq_trans Df De)))(conj(eq_trans Bl(eq_sym(eq_trans Bf Be0)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(YgQ0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen Owned RoomP entry final child cr out
Mi Em Act C Fc Bottom Gap _ Call).
intros p y r Pro Eq Body Flow.
pose proof(N.le_trans _ _ _ TimeE(Ya4 _ _ _ _ _ _ _ _ Pro Call Body))as TimeP.
pose proof(Yn _ _ _ _ _ _ Entry Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Q p).
{ refine(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP z p Mz
(eq_trans(f_equal(@memaddrs 64 _)Eq)De) (eq_trans(f_equal(@be 64 _)Eq)Be0)_ _ Held).
- intros key I;rewrite(f_equal globals Eq:globals p=globals entry);exact(Keys key(or_intror I)).
- intros q L;rewrite(f_equal memory Eq:memory p=memory entry);apply Lower;lia. }
destruct Seed as(_ & item & ad & inner & (Placed & Cache) & _).
destruct(YkR a ws bs item(proj1 Cache)Placed)as(_ & Limit).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals Eq:globals p=globals entry),Keys by now left.
rewrite(dispatch_journal input ctxt s0 k a _ z(strlit "ws")D Site Reach ltac:(split;vm_compute;reflexivity));exact World. }
assert(Ap:YD p child)by(change(YD(Yl p)child);now rewrite Eq).
pose proof Bounds as(BL & LB & BA & AT & AF).
refine(YgQZ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen
(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned RoomP input ctxt s0 k p y child(cr+n2w 103)%w lower r ws
D Visit Ap Fc ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite Eq;exact Fresh.
- intros w High;exact(YYs input ctxt s0 k lower entry p cr child m D U P Entry ltac:(now rewrite Call)Act Fc Link Bottom Mode Pro Eq w ltac:(lia)).
- assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals Eq).
exact(YgQ1 buf cell dir floor packet stop owns chosen input ctxt s0 k lower p r y child m
bs pl rows n bo arr tx log msg fence first sender ca D U P Visit
(ex_intro _ o(conj Out(Yn _ _ _ _ _ _ Origin(Yn _ _ _ _ _ _ At Pro))))
Nib Sp Pl Bounds RoomP Cover Incl Initial Body TimeP Ap Fc(eq_trans(Cells _ _)Link)
(Yeb entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Te)
ltac:(now rewrite H) (eq_trans(Cells _ _)Sent) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ Eq)SenderEntry)
(YgF entry p _ _ _ _ _ ca(Ya1 entry p _ _ _ _ _ Eq) (or_intror Ke))).
Qed.
End TrackCache.
End QdIj.

Module Qa1o.
Import Qag.
Import QcO Qcf QdIj.
Import QccO.
Import QdY.
Import Qj9 QeD Qbix.
Import Qan Qad.
Import QaA QbC.
Import Qb47 QaEM QmO QaCS QdI Qu5 QdZ Qh5 QaR.
Import QdM Qv1.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QzY QaDC QK8 QeH Qas QY Qgg QU Qap4 QMa QaL0 QAZ QaK QZ Qap Qaj QaD Qsb QvG QQ QaVw Qab Qai QBe QJ Qcn Qac QTf QauM QaSJ QIs Q8V Qa5U QaTX Qof QIz Qiv Qw4 Qaa QN QkW QG QQG Qaz Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkC4 sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
Ygo start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbH bs tx log bo arr floor ->
w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
YG ev ->w2n rec+104<=w2n ev ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->evaluate(Yhr,w)=(None,mid) ->
let Q:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Q w ->exists child z last rv ca sender(sp:word 64),reached Yz a YfJ z /\
YVe z ev rec child(n2w 2) /\YiE z(strlit "csnap"::Yfw) /\
Y7 z /\qbb e ev rec z /\Ybu z bs pl rows n bo arr tx log builder msg fence first /\
Yj z child 32=panSem.Word ca /\Yb4 z bs tx msg fence first ca /\
Yj z child 16=panSem.Word sender /\Ycv bs tx msg fence first z sender /\
w2n child+176<=w2n sp /\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child) /\
Q z /\evaluate(YfJ,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap
((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Run Q(Reg & Covered).
destruct Under as(out & Init & Route).
pose proof(Yn _ _ _ _ _ _ Init Route)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yb4B w mid ev rec(proj1 Mw)(proj2(YbtL w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child & s & z & caller & last & rv & Same & Seed & Kind & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
subst caller.
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
pose proof(Yn _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YaDw w s msg Frame Seed Launch)as Start.
destruct(YTq s bs pl rows n bo arr tx log builder msg fence first Start
(Yfh w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yasx s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(YbsQ input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgC e w s ev rec Frame Bank)Pre))as Iz.
destruct(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1(YgC e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
assert(Qs:Q s)by exact(conj(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(Ym8 _ _ _ _ w s Frame Covered)).
pose proof(YgQO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms T J Geo GapKey Sub RoomP Cover Cm Cell K Kind Sp Pre Qs)as Qz.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
assert(Child:child=m).
{ destruct Bind as(_ & _ & _ & L & _).
unfold Ya in Cm,L;rewrite Names in L by auto;rewrite Cm in L;now injection L. }
subst child.
exists m,z,last,rv,ca,sender,sp.
refine(conj Visit(conj Bind(conj Keys(conj(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)
(conj Iz(conj Tz(conj _(conj Kz(conj _(conj _(conj Room(conj _(conj Qz(conj RunO Exit)))))))))))))).
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All Cr)].
- rewrite Close by(cbn;tauto);exact Sp.
Qed.

Lemma registered_stack_frame(x y:S):Yl y=Yl x ->Yce x ->Yce y.
Proof.
intros E(ev & rec & Fr & Lo & Hi & St).
exists ev,rec;exact(conj Fr(conj Lo(conj Hi(YhF x y ev rec(f_equal(@Yx _)E)St)))).
Qed.

Lemma YkCZ sel ws kb input ctxt s0 k lower(a u w mid e:S)v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n YF<=w2n ws ->Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ygo start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbH bs tx log bo arr floor ->
w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
YG ev ->w2n rec+104<=w2n ev ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
let Q:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Q w ->Yu0 w msg ->evaluate(Yhr,w)=(v,mid) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
Q mid /\(v=None ->Yce mid).
Proof.
intros D start builder base U P Nib Sponge Bl Front Bundle Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap
Seed Q Held Launch Run Cases.
assert(Arr:w2n pl<=w2n arr+128)by(destruct Geo as(BL & LB & BA & _);lia).
destruct Cases as[->|[err ->]].
- destruct(YkC4 sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Launch Run Held)
as(child & z & last & rv & ca & sender & sp & Visit & Bind & Keys & Arena & Bank & Tables & To & Key & From & Read & Space & Ptr & Qz & Call & Exit).
destruct(YkC2 cacheTag sel ws kb input ctxt s0 k lower a u z last e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen child rv ca sender sp
D U P Nib Sponge Bl Under Body Cut Journal Geo Front Bundle Sub RoomP Cover Fr Gap Visit Bind Keys Arena Bank Tables To Key From Read Space Ptr Qz Call)as((R & C) & Stack).
split;[|intro;exact(registered_stack_frame last mid Exit Stack)].
exact(conj(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last mid Exit R)
(Ym8 _ _ _ _ last mid Exit C)).
- split;[|discriminate].
exact(YkC8 cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first err cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Seed Launch Run Held).
Qed.
End TrackCache.
End Qa1o.

Module Qcw0.
Import QdM Qv1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qh9 Qd6 Qbe QyV Qas Qxl QeL QT Qn9 Qa2 QU QaaD Qap QaJ QaF QbV QWz QaD QTs QFp Qbr Qqw QatO Qj9 Qsb QxX QQ Qpp QgR Qab Q3J Qao Qbv Qag Q8V QbgO QblY Qaj0 Qiv Qw4 Qsh Qj6 Qis QN Qa3 QBl Qad Qam Qav Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QIs QbK1 Qni QPb.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Current:=(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Let FullState:=fun x=>Current x /\YaUC Reg x.

Lemma Yeue(x:S):FullState x ->Current x /\Reg x.
Proof.
intros(L & y & M & (G & D & B & Low) & R).
exact(conj L(Older y x M D B ltac:(intros;now rewrite G)Low R)).
Qed.

Lemma YcMY(x z:S):
YG ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::Yjf) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
FullState x ->qbb o ev rec z ->FullState z.
Proof.
intros Fr Gap G D B Keep(L & Del)Iz.
split;[exact(Ycj8 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After x z Fr Gap G D B Keep L Iz)|].
refine(YbXs Reg x z(conj G(conj D(conj B _)))Del).
intros q H;apply Keep;intros i I;apply Ypy;[exact Fr|cbn[Yjf List.In]in I;intuition lia|lia].
Qed.
Lemma Yigv(x z:S):
YG ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->
memaddrs z=memaddrs x ->be z=be x ->FullState x ->FullState z.
Proof.
intros Fr Gap E D B L.
exact(YcMY x z Fr Gap(f_equal snd E:globals z=globals x)D B
(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(YoF o x z ev rec E(proj1(proj1(proj1 L))))).
Qed.

Lemma Yigx(x z:S)dst val r:
YG ev ->w2n rec+104<=w2n ev ->YuS[64;72;184]dst val=true ->
FullState x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaU r ->FullState z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof(Ybly x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i & wv & In & -> & ->).
refine(YcMY x z Fe Gap(proj2(Ybi _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Yjf]in In|-*;tauto.
Qed.

Lemma Yigu(x z:S)r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->FullState x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaU r ->FullState z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(Ybj2 x z o ev rec r Mx Fe Gap(proj1(proj1(proj1 L)))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@YCz HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qav.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbI _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YcMY x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Yjf List.In]in I|-*;tauto.
Qed.
Lemma YfJT root(h:S)site f args:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
YJ site f args ->YcC root h FullState site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i(184::Yjf) ->q<>(ev+n2w i)%w) ->
forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Yjf List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YaAb root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(YcMY x z Fr Gap
(YaF8 c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YF7 c z ev _ YabE r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yau6 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YamB Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(YcMY x z Fr Gap
(YbE8 c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YF7 c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.

Lemma Yigw root(h:S)site f args:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
YcE f=true ->YJ site f args ->YcC root h FullState site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At Live Enter Run Flow.
destruct(Yeue x Live)as(L & G).
split;[exact(YfKO cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
destruct(YCm root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yajk Reg z(YP _ _ _ _ Run Mx)(Older x z Mx D B _ Low G)).
intros k I;apply Keys;apply in_or_app;now right.
Qed.

Lemma Ydpr(s t:S)stmt r writers:
Yj7 YJt(YEw writers)stmt=true ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Current s ->Reg s ->
(forall site f args,writers f=true ->YJ site f args ->
Yha stmt s(fun x=>Current x /\Reg x)site f args) ->
evaluate(stmt,s)=(r,t) ->YaU r ->Current t /\Reg t.
Proof.
intros Check M Fe Gap Init Seed Writers Run Flow.
apply Yeue.
pose proof(fun x z=>Yigv x z Fe Gap)as T.
refine(YEG stmt s FullState(fun p=>YJt p || arithmetic_read_only(arithmetic_reader 5)p)
(YDL(YEw writers))M(fun x z _=>T x z)_ _ Check r t(conj Init(Yajk Reg s M Seed))Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(Ydf _(YbP 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YJt in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply Ya8C in Rc;subst q.
exact(Yigu x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(Yigx x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args CheckFn Here.
apply orb_true_iff in CheckFn as[Ar|CheckFn].
{ apply YsG;exact(reader_invocation stmt s FullState f Ar T M site args Here). }
unfold YEw in CheckFn;rewrite !orb_true_iff in CheckFn.
destruct CheckFn as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply YsG.
exact(Yigw stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;exact(reader_invocation stmt s FullState _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply YsG.
exact(YfJT stmt s site f args M Fe Gap(or_introl Cg)Here).
+ apply bool_decide_spec in Credit;apply YsG.
exact(YfJT stmt s site f args M Fe Gap(or_intror Credit)Here).
+ intros x p ls rt rv z Route L Enter Body Fl.
destruct(Writers site f args Wr Here x p ls rt rv z Route(Yeue x L)Enter Body Fl)as(Post & Next).
exact(conj Post(Yajk Reg z(YP _ _ _ _ Body(path_mapped _ _ _ _ M(Yac _ _ _ _ Route)))Next)).
Qed.
End LocalWrite.
End TrackCache.
End Qcw0.

Module Qc7R.
Import Qcw0 Qni.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeD Qci Qr1 QjN Qxl Qke QaaD Qan QaK Qap Qbu QaD QaV QBF Qbr QaM QQ Qa6 Qab Qai Qao QJ Qcn Qac Qag Qasl QIs QclP Qaj0 Qis QN QG QRJ.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Live:=(fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\Reg x).
Lemma YcMH(x y:S):
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yx y=Yx x ->
memaddrs y=memaddrs x ->be y=be x ->Live x ->Live y.
Proof.
intros M Fr Gap E D B(State & Held).
split;[exact(Ya3r cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x y Fr Gap E D B State)|].
refine(Older x y M D B _ _ Held).
- intros key _;now rewrite(f_equal snd E:globals y=globals x).
- intros q _;now rewrite(f_equal fst E:memory y=memory x).
Qed.

Lemma YicB(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaU v ->Live y) ->
Yj7 YJt(YEw arm)yes=true ->
(forall u,reached Yby en yes u ->forall site f args,arm f=true ->YJ site f args ->
Yha yes u Live site f args) ->
reached Yby en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached Yby en b m /\Live m /\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached Yby en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgP _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(YCt _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YP _ _ _ _ Exec Ms)as Mp.
refine(YcMH pre u Mp Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaU v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(Ydpr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Reg Older u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap(proj1 Iu) (proj2 Iu) (ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YcMH last t(YP _ _ _ _ Bind(path_mapped _ _ _ _ M Site))Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
End TrackCache.
End Qc7R.

Module QdIk.
Import Qan Qvr.
Import QTN Qb46 QafT Qaz QhC.
Import Qa5Z QbUg Qbn2 QaCS QcU QcC QaA QdZ.
Import Qb45 Qbsi QaEM QbKX QarY QaJp QmO Ql0 QWe QaK Qgx Qad Qiv Qaq Qah Qew QbM Qcm QaR Qar.
Import Qcw0 QclP QdI Qu5 QbC.
Import QdM Qa7j QZj QaO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL Qaa3 QZi QJ3 QaE6 QeD Qas QT Qke QaaD Qbcr Qm7 Qan QaK QbF Qap Qbu QaE Qaj QaD Qhk Qbr QsK QQ Qa6 Qsk Qn5 Qab QFb Qai Qao QJ Qcn Qasl QIs Q8V Q0T QaUJ Qof Qis Qnu Qaa QN Qa3 QG Qam.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YicA sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YD h ev ->Ybd h ->
YdG h bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
YJ site(strlit "get_account")args ->
Yha(before_mark gc_m1 Yby)h
(fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order(out & Init & Origin)Nib Sp Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route
(Live & Reg & Covered)Enter Body Fl.
split;[exact(YfK3 cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
Decl Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(_ & _ & _ & Index & _).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ybdo h x site args(proj1 M)At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(YrB a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yh2 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Yk7 bs tx msg fence first h c addr
(Yt6 h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+ refine(YdQ5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower Decl U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv addr _ Body Lz Addr Kc Re).
exists out;exact(conj Init(Yn _ _ _ _ _ _ Origin Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(YvE bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ & _ & ByteZ & _).
refine(YLf dir tx(w2n arr+128)chosen c z Mx(Ym8 _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
* intros h0 H.
pose proof(proj1(proj1 Re))as(hh & os & fs & wm & PtrZ & _ & Max & _).
unfold Yo in PtrZ,H;rewrite PtrZ in H;injection H as <-.
destruct(Yarg c z(w2n hh)rv(proj1 Mx) (ex_intro _ hh(conj PtrZ(conj(N.le_refl _)Max)))Body)as(topZ & Q & Span).
exists topZ;exact(conj Q(proj1 Span)).
* refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
* intros b len O LowZ _ watch CellZ;apply Frozen;split;[unfold YA in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.

Lemma Yicz sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->G h ->
evaluate(before_mark gc_m1 Yby,h)=(r,t) ->YaU r ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t /\G t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub G L Gh Run Flow.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
refine(Ydpr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G
(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)h t _ r YXj
(proj1 Yacv)M Fr Gap L Gh _ Run Flow).
intros site f args Name Here;unfold YXj in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(YicA sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns chosen
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub Here).
Qed.
End TrackCache.
End QdIk.

Module QdIl.
Import Qan Qauu Qc7N QaEM Qu5 QdZ QbC QaA QaCS QdI QmO.
Import QatE QdM Qv1.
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
Import QbL QZi QhC QzY QeD Qb9 QeH Qas QT QU Qke Q7d QKT Qas0 QAZ QakI QmD QaK Qap Qbu QaD QaV QsK QQ QbZ QeV Qab Qai Qao QJ Qcn Qac Qald QaX7 QatR QIs QarU QaqW Qof Qap5 Qis Qaa QN QdY Qa3 QG Qaz.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma Yicy sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
forall branch h root,(branch=gc_col /\root=gc_col \/branch=YcN /\root=before_mark YrQ YcN) ->
reached Yby en branch h ->
Ybt a log ->
(exists child,YG1 h child msg) ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha root h(fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap Under Nib Sp Pl Bounds Room Cover Sub G branch h root Kind At(Journal & Cap) (child & Packet)
site args Here x p ls rt r z Route(State & Reg & Covered)Enter Body Fl.
split;[exact(YfKi cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)
site args Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Bank & Quiet & Words & Ix & Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YMU x site _ args p ls rt Here Enter)).
- exact(proj2(YrB a u h x z YrQ YcN site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(YaCC hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(YaPG h x child hit site args Mh Act L Here)as(Gas & Names & ->).
destruct(YbcV x child bs pl rows n bo arr tx log builder msg fence first
(Yau1 h x child msg Packet Gas Names)Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[QZi.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjh(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:QeD.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb2 x c _ _ _ _ _ _(Qb9.Ya1 x c _ _ _ _ _ eq_refl)Created)).
assert(Jc:Ybt c log).
{ split;[exact J|].
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj2 journal_globals_fixed));exact Cap. }
destruct Bounds as(BL & LB & BA & AT & AF).
exact(covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns c z rv sender a chosen
D U P Nib Sp Pl ltac:(lia)ltac:(lia)Under Visit Tc Sub Room Cover Addr Kc Jc
(conj BL(conj LB(conj BA(conj AT AF))))High Body Time
(conj(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)
(Ym8 _ _ _ _ x c eq_refl Covered))).
Qed.
End TrackCache.
End QdIl.

Module QdIm.
Import Qas Qqa QgW Qe0.
Import Qad.
Import QaJp.
Import QccI Qbe6 Qmk QmO QaCS QcU QcC QaRR Qcf QsK QJt Qbgi QaxV Qew Qah QbM QbC Qap.
Import QcwZ QaCK QaEM QauN Qaq.
Import QdM Qa7j QZj QaO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import QaA QbL QUL QhC QvN Qb9 Qamx Qbge QDP Qas QY QT QU Qke QaiJ QbDJ QacO QmD Qap Qbu QaD Qhk QvG QsK QQ Qgr QOR Qbq QjK Qao Qac QbKh QIs Qbsa QbDN Qof Qiv Qis Qi8 QN Qaq Qar Qa3 QaO Qad Qcd.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YicD sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yj s ev 168=Yj s msg 152 ->Yjr s msg 152 ->
Ya s(strlit "contract_address")ca ->Yb4 s bs tx msg fence first ca ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in
YJ site(strlit "warm_address")args ->
Yha(before_mark gc_m2 Ygs)s
(fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Bs Tx Fence Incl G Here x p ls rt r z Route(Live & (Reg & Links) & Covered)Enter Body Fl.
split;[exact(Ydp1 cacheTag sel ws kb a e o s ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=QUL.Ynr).
{ change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(Ybg4 _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(Y0x(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YcNd s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(proj1 Idx)as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(Tr hp Ptr)as(row & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
destruct(Y92 s t ev(Yv row)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en & fin & value & Entry & ExitFin & Names & Tab & Key & V & SetCall).
pose proof(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Idx)as(Rm & Cache & IdxE).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yv row))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yhs s en hp row(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(YcjN en bs tx msg fence first ca hp row Ce SlotE H(proj1 Re))as Query.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns s en Entry
(conj Reg(conj Links(YMX s dir _ _ chosen owns Incl Covered))))as(A & B & C).
pose proof(YdRa en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns
row hp ca _ value Bs Tx Fence Me A B C(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as Post.
assert(End:Yl z=Yl fin)by exact(eq_trans(eq_sym Exit)ExitFin).
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az & Bz & _).
refine(conj(conj Az Bz)(Ym8 _ _ _ _ fin z End _)).
destruct(YaSE en fin bs tx msg fence first row hp ca _ value owns Bs Tx Fence
Me(proj1 A) (or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as(_ & W & _ & top & Pt & Grow).
destruct(evaluate_invariants _ _ _ _ SetCall)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)chosen en fin Me(Ym8 _ _ _ _ s en Entry Covered)_ Dom Byte _ _ _).
- intros h Ph;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as <-;exists top;auto.
- refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(Yh guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- intros b len O _ _ addr Cell;exact(W b len addr(Incl b len O)Cell).
Qed.
End TrackCache.
End QdIm.

Module QdIn.
Import Qavh.
Import Qatf QdM QTD QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbL Qbe QUL QhC Qb9 Qao2 Qas QT QU Qke QaaD QajZ QakI QaiJ QacO Qm7 QmD Qan QaK Qap Qbu Qaj QaD Qhk QaV QvG QsK QQ QbZ Qab Qai QjK Qao QJ Qcn Qac Qas2 QatQ QIs Qaut QauN Qsv QSZ Qof Qis Qi8 Qaa QN QkW Qa3 QG.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import Qag.
Import QcC QaG.
Import Qb40 QbXX Qcf QnF Qap Qac Qaq.
Import QccN QaJp QmO QaCS QdI QcU QaA QbC Qcm Qew Qah QbM Qad Qnl QaDn Qu5 QdZ Qaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe QjY QaCM Qbdq Qiw Qas QT QU Qan QaK QZ Qaj QaD Qhk QQ QbZ QbS Qab Qai Qao QJ Qcn Qsv QSZ Qaa QN Qa3 QG Qae.
Import Qai2 Q90 Qiv Qw4 QaR Qvr.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcMC QhC Qb9 QaEM.
Theorem YidE input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target(X:word 64->N->Prop)cell dir floor packet(stop:word 64)(owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Yb4 en bs tx msg fence first target ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygo start main sys ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,X b len ->owns b len) ->G en ->R en ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->G z /\R z.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode G R(out & Init & Origin)Nib Sp Pl Bounds Gap Room Sub Incl Reg Rx Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya4 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof Bounds as(BL & JB & BA & AT & AF).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(YdQ4 input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Origin At)))
(Yn _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_intror(Yb2 en x _ _ _ _ _ _(Ya1 en x _ _ _ _ _ eq_refl)Mode)) (proj1 Gx)(proj2 Gx)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Exit.
assert(Same:Yl z=Yl last)by(subst z;reflexivity).
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top & _ & _ & _ & H & _).
split.
- apply(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(YadO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top
My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+ intros;now rewrite Dg.
+ intros q _;exact(f_equal(fun g=>fst g q)Data).
- apply(Ym8 _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm & _ & Bt & _).
refine(YLf dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+ intros h H0.
pose proof(proj1(proj1 Gx))as(hp & os & fs & wm & Ptr & _ & Max & _).
change(Yo x h)in H0;unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(Yhk(Yh guestFn_get_account_optional)x y(w2n hp)_(proj1 M)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q & Q & Span).
exists q;split;[unfold Yo;now rewrite Dg|exact(proj1 Span)].
+ rewrite Dg;refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+ rewrite Dg;refine(Yao(Yae false)YgW _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+ intros base len Own High _ watch Cell;rewrite <-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);refine(created_alive_word input ctxt s0 k sys en z ret lower bs pl rows n bo arr tx log buf msg fence first target owns watch
D Sys Visit U P Time Sponge Ix Addr Mode(proj1(proj1 Reg))_ Whole).
split;[unfold YA in Cell;lia|exists base,len;exact(conj(Incl base len Own)Cell)].
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma Yict sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Y7y s ev bs tx msg fence first ca ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
YJ site(strlit "is_account_alive")args ->
Yha(before_mark gc_m2 Ygs)s
(fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route(Live & Reg & Covered)Enter Body Fl.
split;[exact(YfJt cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(Yg5 _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(Y5h s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yhw(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(Yfh w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
exact(YidE input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca chosen cell dir floor packet stop owns
D Site Rp U P Lz Floor Index Addr Cx Under Nib Sp0 Pl Bounds ltac:(lia)Room Cover Sub
(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w en eq_refl Reg)
(Ym8 _ _ _ _ w en eq_refl Covered)Body).
Qed.
End TrackCache.
End QdIn.

Module QdIo.
Import Qaz Qb9 Qaq QaR.
Import QarU QbKZ QUl QVf Qh5 QYy QaJp QaCS QdI QcU QaA QbC Qcm Qew Qah QbM Qad QmO Qu5 QdZ QaEM.
Import QZj Qv1 QdM QbgQ.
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
Import QbL QaKI QaV9 QUL QhC Qa07 Qb9 Qas QT QU Qke Qbxo QaY6 QajZ QakI QaiJ QacO QmD Qan QcK QaK Qap QTN Qbu QaE Qaj QaD Qhk QaV QvG QsK QQ QbZ Qa6 QeV Qab Qai Qbq QjK Qaf Qao QJ Qcn Qac Qb4P QbKO QbKQ QIs Qavh Q0T QaUJ Qof Qiv QbA Qis Qe4 Qnu Qi8 Qaa QN QkW Qa3 QG.
Import Qdj Qcs QSM.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yicv sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Y7y s ev bs tx msg fence first ca ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
YJ site(strlit "account_deployable")args ->
Yha(before_mark gc_m2 Ygs)s
(fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub Extra Here x p ls rt r z Route(Live & Reg & Covered)Enter Body Fl.
split;[exact(YfJJ cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite Y9y,Yae2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(Y5h s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YD w ev).
{ destruct(Y92 s w ev(Y8(memory s)ev 168)ca M K0 Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YD;rewrite(f_equal globals Exit:globals w=globals endw),
(YUD en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YbE1 input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YP _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(YP _ _ _ _ Call(YP _ _ _ _ Warm M)).
destruct(Ya3H ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(YbEZ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yfh x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeK x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
* destruct Under as(out & Init & Path).
destruct Cx as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY en bs tx msg fence first owns X(proj1(proj1 Re))RX)as Both.
pose proof(YbpS en bs tx msg fence first ca wide Both(or_intror Address)Al)as Query.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct(YaP8 _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide en z rv
D U P Nib Sp0 Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path Rp)))V Body Lz Room
(fun b len H=>or_introl(Cover b len H)) (ex_intro _ ca(conj Addr Query))
(Y8t _(or_introl eq_refl)en lower bs tx msg fence first wide ca Mx
ltac:(left;apply Cover;left;left;left;left;auto)ltac:(left;apply Cover;left;left;right;auto)Addr Query)
(conj Both(proj2(proj1 Re))) (proj2 Re))as((Tables & Cat) & Links).
exact(conj(conj(Yd4 z bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)Links).
* destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)chosen en z Mx(Ym8 _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
-- intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yhk(Yh guestFn_account_deployable)en z(w2n hp)_(proj1 Mx)
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top & Pt & Span).
exists top;exact(conj Pt(proj1 Span)).
-- refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- refine(Yao(Yae false)YgW _(Yh guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- intros b0 len O High _ watch Cell.
destruct Bounds as(BL & LB & BA & AT & AF).
refine(deploy_word owns watch Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(proj1(proj1 Re))_).
split;[unfold YA in Cell;lia|exists b0,len;exact(conj(Sub b0 len O)Cell)].
Qed.
End TrackCache.
End QdIo.

Module QdIp.
Import Qan Qasl Qbr Qag.
Import Qc7R Qcw0 QdIk QdIl QdIm QdIn QdIo QaEM QdI Qu5 QdZ QbC QaA Qaut QaaD Qni.
Import QatE QdM Qv1.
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
Import QbL QZi QhC QzY QeD Qb9 QeH Qas QT QU Qke Q7d QKT Qas0 QAZ QakI QmD QaK Qap Qbu QaD QaV QsK QQ QbZ QeV Qab Qai Qao QJ Qcn Qac Qald QaX7 QatR QIs QarU QaqW Qof Qap5 Qis Qaa QN QdY Qa3 QG Qaz.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem YicC sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Ybt a log ->G en ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(Yby,en)=(r,t) ->Yaf r ->
let Q:=fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x in
Q t \/exists m last,reached Yby en YcN m /\Q m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last /\
(exists child,YG1 m child msg) /\
(forall site args,YJ site(strlit "increment_nonce")args ->
Yha(before_mark YrQ YcN)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:Y3S en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached Yby en Ygs w ->YakW msg a w ev).
{ intros w At;exact(proj2(YaYN input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcN) ->
exists child,YG1 h child msg).
{ intros branch h At Kind;refine(Ya70 msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YaxQ msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
pose proof(Yicy cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D Work High Before After U P Site R Body Low M Fr Gap Under Nib Front Pl Bounds Room Cover Sub)as Nonce.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct Yacv as(_ & Short & Reads & Inc).
pose proof(YicB cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older en)as Stage.
destruct(Stage _ _ _ _ _ en t r(fun _=>false)M Fr Gap C1
(fun y v=>Yicz cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first y v cell dir floor packet stop owns chosen
D Work Before After U P Site R Body Low M Fr Gap Target Floor Order Under Nib Front Pl Bounds High Room Cover Sub Init Held)
Short ltac:(intros x _ site f args Bad;discriminate Bad)(reached_root _ _)Run Flow)
as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
pose proof(proj2(Yb35 input ctxt s0 k lower a u en m ev bs tx msg fence first
D U P Site R Body Low M Sender Visit)ca Arg Key Link)as ReadSeed.
pose proof(path_mapped _ _ _ _ M Visit)as Mm.
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Ygs,m)=(v,y) ->YaU v ->Q y).
{ intros y v.
refine(Ydpr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older m y _ v YL5
Reads Mm Fr Gap(proj1 Im) (proj2 Im)_).
intros site f args Name Here.
unfold YL5 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct ReadSeed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & L & T & K & C & _).
exact(YicD cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(w2n stop-w2n packet)owns chosen
Before After Mm Fr Gap L T K C ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)
ltac:(apply Cover;left;right;auto)Sub Here).
- apply bool_decide_spec in A;subst f.
exact(Yict cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen
D Work Before After U P Site(Yn _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here).
- apply bool_decide_spec in B;subst f.
exact(Yicv cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen
D Work Before After U P Site(Yn _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here). }
destruct(Stage _ _ _ _ _ m last r YNR M Fr Gap C2 Prefix Inc
ltac:(intros x A site f args Name Here;unfold YNR in Name;apply bool_decide_spec in Name;subst f;
exact(Nonce gc_col x gc_col(or_introl(conj eq_refl eq_refl))A Journal(Contract _ _ A(or_introl eq_refl))site args Here))
Visit Rest Flow)as[Done|(y & z & Hit & Iy & Tail & Final)].
- left;exact(YcMH cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older
last t(YP _ _ _ _ Rest Mm)Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)
(f_equal memaddrs Exit)(f_equal be Exit)Done).
- pose proof(Contract _ _ Hit(or_intror eq_refl))as Facts.
right;exists y,z;refine(conj Hit(conj Iy(conj Tail(conj(eq_trans Exit Final)(conj Facts _))))).
exact(Nonce YcN y _(or_intror(conj eq_refl eq_refl))Hit Journal Facts).
Qed.
End TrackCache.
End QdIp.

Module QdIq.
Import QasO QdIp Qc7R Qcw0 QaEM QdI Qu5 QdZ QbC QaA Qan Qni QdO QbM.
Import QatE QdM Qv1.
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
Import QhC QPW Qci Qr1 Qas QzH QjN Qkg QkI Qqi QT QU Qke QaaD Q7d QAZ Qamf Qkb Qau QmD QaK Qap Qbu Qaj QaD QaV QBF Qbr QaM QQ QeV Qab Qai QfO Qao QJ Qcn Qac Qag QauT QIs Qauu Qas1 Qof Qis Qaa QN QkW Qa3 QG Qaz QRJ QnL.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark YrQ YcN).

Lemma Yicu sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->
owns packet bytes ->w2n msg+176<=w2n packet ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in
Yha(before_mark mark body)h(fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here Owned Room G x p ls rt r z Route(State & Reg)Enter Body Fl.
split;[exact(YfJG cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args
D Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Ix & Quiet & Words & Idx & Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgN mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(YwH _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YaM5 start a Yz lower site' x args Map
(Qau.Yad _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(YIp(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(YUk(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(YOX(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
refine(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room x z
(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R'))Dom Byte _ Keep Reg).
intros key I;rewrite Gm,FLOOKUP_UPDATE;vm_compute in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
Qed.

Theorem Yicx sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Ybt a log ->G en ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(Yby,en)=(r,t) ->Yaf r ->
let Q:=fun x=>YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x in
Q t \/exists h z w last v,reached Yby en YcN h /\Q h /\Yl t=Yl z /\
evaluate(YcN,h)=(r,z) /\reached YcN h Yhr w /\Q w /\
evaluate(Yhr,w)=(v,last) /\Yl t=Yl last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start builder Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(YicC cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen
D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub Journal Held Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaU v ->Q pre).
{ intros pre v Prefix Good.
refine(Ydpr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older h pre _ v YRf
Ybz4 Mh Fr Gap(proj1 Bank) (proj2 Bank)_ Prefix Good).
intros site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(Yicu sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first YrQ YcN site args cell dir floor packet(w2n stop-w2n packet)owns chosen
D Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here Owned Room). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path YrQ(Seq Yhr(panLang.Return(panLang.Const(n2w 1))))w YcN h /\
reached Yby en(Seq Yhr(panLang.Return(panLang.Const(n2w 1))))w /\
evaluate(Seq Yhr(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgP _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w & last & Path & Visit & _ & Bind).
right;exists w,last;auto.
- exact(YCt _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w & last & Path & Visit & Bind)].
{ left;assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YcMH cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older z t(YP _ _ _ _ Rest Mh)Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(YcMH cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older pre w(YP _ _ _ _ Exec Mh)Fr Gap
(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Ret)|(_ & Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as <- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+ exfalso;exact(YcbF w last ret Test).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End QdIq.

Module QcML.
Import QaA QbM.
Import Qv1 QdM QZj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import Qkh Qa61 QDj QPl QbjO Qbdw Qaxv QKJ QbuE Qan Qap QbQ QaD QbY QQ Qab Qiv Qsh QN Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import Qb48 QaEM QbK1 QPb Qeb Qas QaG Qac QJ QN.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Context(cell dir packet:word 64)(floor bytes:N)(owns chosen:word 64->N->Prop).
Let Reg:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen.
Definition YcM9(x:S):=
(((Ykc e x ev ev ev ev ev ev rec watch /\
(Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot e x bs tx /\YaUC Reg x)) /\
Yab x ev /\Y7 x) /\record_words e x rec).

 
Lemma Yiic second early:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs<=w2n arr+128 ->
w2n rec<=w2n watch ->mapped e ->YbY e Yc3 Yc2 YF ->w2n YF<=w2n bs ->YG ev ->w2n rec+104<=w2n ev ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y1H(creation_cut early second)e(YcM9).
Proof.
intros Sub Low Level M Layout Floor Fe Gap Front Before After.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct I as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
enough(Out:fresh_output x z hp(Yaa hp size)).
{ destruct I as((((_ & Cell) & Ix & Snap & Del) & Buf & Ga) & Words).
destruct(YbZA x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
assert(Iz:Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YKn cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qkh.YeG e z ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
assert(Sz:QdM.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ycb e x z bs tx Snap
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
assert(Next:Reg z).
{ destruct Del as(y & My & (Gy & Dy & By & Wy) & Init).
destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YdRb y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp _ chosen
My Sub Low _ Init T Al Span _ _ _ _).
- unfold Yo in *;now rewrite <-Gy.
- intros key A;rewrite <-Gy;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- now rewrite Dom,Dy.
- now rewrite Byte,By.
- intros q Lo End;rewrite Keep,Wy;try reflexivity;change(w2n Yy)with scratchStart in Span;lia. }
pose proof(YP _ _ _ _ Run Me)as Mz.
refine(conj(conj(conj(conj Empty Cz)(conj Iz(conj Sz(Yajk Reg z Mz Next))))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(YaUu e en second _ M Layout(YaNn early second e en f args Visit))as ScratchE.
destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(YaSR x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Ya3l entry z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
- exact(Ya3k entry z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End QcML.

Module QdIr.
Import Qv1 QdM QZj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QLy QaeS Qaxv QeD QWK Qas QaKl Qkb Qau Qel QeJ Qan QaK Qap QbQ Qaj QaD QaV QhE QawO QbY QUu Qbr QvG Qte QpV QQ Qa6 QbS Qab Qai Qao QJ Qcn Qac Qag QaeV QbKM QbKT QbHF Qof QKD Qbj3 Qiv Qw4 Qaa QN QG Qv7 Qaw Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qat1 QcML QaEM QbK1 QQ.
Lemma YkC1 sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet bytes(owns chosen:word 64->N->Prop):
owns packet bytes ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec q ->
YcM9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YcM9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen z.
Proof.
intros Owned Room Before After Cs Root Here Mx Fr Gap Clear((((_ & Cell) & Bundle & Snap & Del) & Buf & Ga) & Words)Enter Body Fl.
set(Reg:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen).
pose proof(YbdK Reg(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room)x Del)as Live.
destruct(Yayv x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_ & _ & _ & _ & Slot).
assert(Id:YeG x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(YeY1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room cacheTag start x z x ev rec ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After
(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as(_ & Next).
assert(Empty:YeG e x ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(expand_create_bundle cacheTag sel ws kb start e x z site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf
Before After Cs Root Here Mx Fr Gap Clear
(conj(conj(conj(conj Empty Cell)(conj Bundle Snap))(conj Buf Ga))Words)Enter Body Fl)
as(((Watch & Pin & Step) & Placed) & Rec).
exact(conj(conj(conj Watch(conj Pin(conj Step(Yajk Reg z(YP _ _ _ _ Body Mx)(Next Live)))))Placed)Rec).
Qed.
End TrackCache.
End QdIr.

Module QdIs.
Import Qan Qvr.
Import QTN Qb46 QafT Qaz QhC.
Import Qa5Z QbUg Qbn2 QaCS QdI QcU QcC Qu5 QbC QaA QdZ.
Import Qb45 Qbsi QaEM QbKX QarY QaJp QmO Ql0 QWe QaK Qgx Qad Qiv Qaq Qah Qew QbM Qcm QaR Qar.
Import QZj QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QhC QyJ QJ3 QeD Qb9 QR9 Qas Qxq Qcj QT Qm7 Qb8 QaK Qap QaE Qgx QbQ Qaj QaD Qhk QaV Qte QsK QQ Qsk Qn5 Qab Q5G QaeA Q3P Qai Qao QJ Qcn Qac Qsv Q0T Qaic Qiv Qnu Qaa QaG QN QG Qam Qjh Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import Qi7 Qkh QLy QJ3 QeD Qas QY QT QaRj Qbiy QbuD QaKl Qm7 Qan QaK QZ Qap Qaj QaD Qhk QUu QpV QsK QQ Qa6 Qsk Qn5 Qab QXQ Q8P Qai Qao QJ Qbv Qcn QbHF Q0T QaUJ Qof Qnu Qaa QN QkW QG Qam.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QbKT QcML QbK1 QdI.
Lemma YkC3 X q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Yh guestFn_op_create)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->YJ site(strlit "get_account")args ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
YcC(creation_prefix false)e(YcM9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here
(out & Init & Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G x p ls rt r z At
((( (Watch & Cell) & Seed & Snap & Del) & Buf & Ga) & Words)Enter Body Fl.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
destruct(YfJV cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args
D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here x p ls rt r z At
(conj(conj(conj(conj Watch Cell)(conj Seed Snap))(conj Buf Ga))Words)Enter Body Fl)
as(((WatchZ & Pin & Step) & Placed) & Rec).
destruct(YbdK G(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel Owned Room)x Del)as(Reg & Covered).
destruct Scan as(Ie & (Idx & Target) & _).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YrB a u e x z YiY(Yh guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(Ya3s start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct(Ybdn start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom & Byte & Keys & Writes) & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yh2 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(YP _ _ _ _ Body Mx)as Mz.
refine(conj(conj(conj WatchZ(conj Pin(conj Step(Yajk G z Mz _))))Placed)Rec).
pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+ refine(YdQ5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv key _ Body Time Addr Key Re).
exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key(YvE bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ & _ & ByteZ & _).
refine(YLf dir tx(w2n arr+128)sel c z Mx(Ym8 _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
* intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yarg c z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(topZ & Q & Span).
exists topZ;exact(conj Q(proj1 Span)).
* refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
* intros b len O LowZ _ addr CellZ;apply Frozen;split;[unfold YA in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
End TrackCache.
End QdIs.

Module QdIt.
Import Qv1 QdM QZj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QLy QaeS Qaxv QeD QWK Qas QaKl Qkb Qau Qel QeJ Qan QaK Qap QbQ Qaj QaD QaV QhE QawO QbY QUu Qbr QvG Qte QpV QQ Qa6 QbS Qab Qai Qao QJ Qcn Qac Qag QaeV QbKM QbKT QbHF Qof QKD Qbj3 Qiv Qw4 Qaa QN QG Qv7 Qaw Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QcML QdIr QdIs QbK1 QaEM QdI Qu5 QdZ QbC QaA Qaz.
Lemma YkC7 X ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
G e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
forall q,Yel ev rec q ->Yen ev rec q ->cellP e ev rec q(memory e q) ->
YcM9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub0:forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len)by(intros;apply Cover;now left).
assert(LowArr:w2n bs<=w2n arr+128)by(destruct Bounds as(A & B & L & _);lia).
set(Layout:=fun x:S=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\QdM.account_snapshot e x bs tx /\YaUC G x).
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0(Old & Snap & Del);split.
- exact(YzH cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- split;[|exact(YbXs G x z(proj1 D0)Del)].
destruct D0 as((_ & Dom & Byte & Below) & _).
exact(Ycb e x z bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Old Dom Byte Below)). }
refine(YaTR e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(Yiic cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel d false Sub0 LowArr Level M Scratch Floor Fr Gap Front Before After)
e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(YgN YiY _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(YkC1 cacheTag X ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet(w2n stop-w2n packet)owns sel Owned Room
Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+ exact(YkC3 cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args cell dir floor packet stop owns sel D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here Under Nib Sp Pl Bounds KeyGap Room Cover Sub).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:YeG e e ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(conj(Yja e bs tx)(Yajk G e M Reg))))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma YkC5 sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
G e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
Yds cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot a pre bs tx /\G pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor & Order & Ix & _)Target Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YjR e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.Ydg in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(YkC7 sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)
U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub Reg pre r Run Flow _ Cls Hand Cell)
as(((_ & Stored & Snap & Del) & _) & _).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
split;[exact Stored|split].
- exact(Ycb a e pre bs tx(YdM a a e bs tx Ea(Yja a bs tx))Snap).
- exact(YbdK G(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)pre Del).
Qed.
End TrackCache.
End QdIt.

Module QdIu.
Import Qa1o Qa5S QcO Qb8 QsG QkW.
Import QdIq QdIt QaEM QaCS QmO QdI Qu5 QdZ QbC QaA QbTD QaEJ.
Import QdM Qv1.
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
Import Q0F QhC QEr QK8 QeD QKJ QPW Qas QY QU Qke Qamg Q7d QWA QAZ QeJ QmD Qan QaK QbQ Qaj QCD QaD QaV QhE QQu Qbr Qsb QvG Qte QQ QbS Qab Qai Qcf QJ Qcn Qac Qag Qao4 Qap6 QIs QasO Q8V Qat1 QzO Qof QIz QadX Qiv QeX Qaa QN QG Qaz Qv7 Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma Yicw sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YF<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
w2n(YE bs)+64<=w2n log ->Ybt a log ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
YHD d e ev rec ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let Reg:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Reg e ->
Reg t /\Yce t.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender
Under Nib Sp Pl Bounds Room Cover Sub Reg Held.
pose proof Ctx as(_ & _ & Setup).
assert(Shift:forall x y,Yl y=Yl x ->Reg x ->Reg y).
{ intros x y Eq(R & C).
exact(conj(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y Eq R)
(Ym8 _ _ _ _ x y Eq C)). }
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YkC5 cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Under Nib Sp Pl Bounds High Room Cover Sub Held)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(Place:forall x:S,Yaw x ev rec ->Yce x).
{ intros x St;destruct(YeK x ev rec St)as(sp & _ & L & H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
assert(ErrStack:forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
{ intros ex E0.
destruct(YaNh input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low
Me Fr Gap Ctx Run Flow)as[(((St & _) & _) & _)|((val & H) & _)].
- exact(Place t St).
- congruence. }
pose proof(YaUq root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YO0 e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- split;[exact(proj2(proj2(EarlyB t _ Early eq_refl)))|].
destruct(Setup t _ Early eq_refl)as(((St & _) & _) & _);exact(Place t St).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Ix & Pass).
set(en:=set_locals ls(dec_clock caller))in *.
destruct(YVX d e en(proj1 Me)At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:YMA a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre & Spre & Gpre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(YdM a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(Yby,en)=(rr,mid) ->Yaf rr ->
Reg mid /\
(Yaw mid ev rec \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) /\Yce mid) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(Yicx cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Under Nib Sp Pl Bounds Room Cover Sub Journal(Shift pre en Eq Gpre) (conj Init(conj Ben Sen))BodyRun Good)
as[(((((St & _) & _) & _) & _) & Done)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:Yp7 rr).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(YaYM input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1(proj1 Live)))))Call Rest F)as Launch.

assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> & _)|(-> & Err)];auto. }
destruct(YkCZ cacheTag sel ws kb input ctxt s0 k lower a u w last e v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sp Pl Front Bundle Under(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))
Body Low(proj1 Journal)Bounds High Sub Room Cover Fr Gap(proj1 Iw) (proj2 Iw)Launch Test ChildCase)as(Done & Placed).
split;[exact(Shift last mid Exit Done)|right].
destruct Cases as[(H & Ret)|(_ & Bad)].
- left;exact(conj Ret(registered_stack_frame last mid Exit(Placed H))).
- now right. }
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
+ exact(conj(Shift mid t Back(proj1(Step _ Throw eq_refl))) (ErrStack err eq_refl)).
+ set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:Yl post=Yl mid)by exact(QWA.frame_set_var mid _ val _).
enough(Reg w /\Yce w)as(Rw & Pw)by exact(conj(Shift w t Back Rw)(registered_stack_frame w t Back Pw)).
destruct(Step _ Call Logic.I)as(Gmid & Alt).
pose proof(Shift mid post F Gmid)as Gpost.
destruct Alt as[St|[(E & Sw)|(ex & E)]].
* assert(Mp:mapped post)by exact(YP _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(Yei mid post ev rec(f_equal(@Yx _)F)St)as(Stack & Bank & Record).
split;[|exact(Place w(YXv _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Bank Record Tail Go))].
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
Stack Tail Go)as Refund.
destruct(Yc4W post w Refund)as(Dom & Byte & Keys).
exact(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room post w Mp Dom Byte Keys(YaJZ post w Refund)Gpost).
* injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r post w _ Hs Tail)as(ret & ->).
assert(Ew:Yl w=Yl post)by(rewrite(QCD.started_skip post w ret Hs Tail);reflexivity).
exact(conj(Shift post w Ew Gpost)(registered_stack_frame mid w(eq_trans Ew F)Sw)).
* discriminate E.
Qed.
End TrackCache.
End QdIu.

Module Qcw1.
Import QccP Qb49 QccQ Qb44 QDP QaVl QayA Qb9 QE0 QyV.
Import QIQ QMx Qa62 Qax5 Qj7 Qan QZ QbK QaW Qag Qof QWN QbZi QWO QWC Qw4 Qsh.
Import QPb.
Import QbPT Qb5a QbK4 Qbu Qxq.
Import QhC QyJ QST QR1 QeD Qas Qkg Qcj QT QeJ QaK Qbg Qcc QaE Qgx QbQ QaD QaV Qte QQ QbZ QbS Qab Qai QcO QJ Qac QVW Qxi QKD QUe Qiv Qaa QaG QmP QN QdY QG Qj3 Qad Qbl Qjh Qaw Qae.
Import Q5W.
Import QbZt QbZu QbZv Qia Qjp.
Import QbD9 QbK2 Qbsi QbK3 Qu5 QdI QdZ QbC QaA.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YkDX input ctxt s0 k lower(s en t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start Yz s ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n ws ->YG ev ->w2n rec+104<=w2n ev ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
let builder:=BuilderKeyBuffer buf in
reached Yz s Ybm en ->lower<=clock t ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
YWx en en bs tx msg fence first ->YaI7 en t rec ->
Yaw en ev rec ->Y7 en ->Yn5 en ev rec ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->G en ->G t /\Yce t.
Proof.
intros bytes D start(o & Out & Path)Nib Sp Pl Bounds Cover U P Front Parent Sep Incl Room G builder Main Time Launch T J Rows Layout Stack Arena Between Seed Init.
pose proof(Yn _ _ _ _ _ _ Path Main)as Origin.
pose proof(Yn _ _ _ _ _ _ Out Origin)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(CutTime:lower<=clock(snd(evaluate(Ybm,en))))by(rewrite Launch;exact Time).
split.
2:{ refine(YkD4 input ctxt s0 k lower en t ev rec D M Root U P CutTime Me Arena Parent Sep Stack Between
(Yb7K false en t ev rec(proj1 Me)Arena Parent Sep Stack Between Logic.I Launch)_).
destruct Rows as(from0 & to0 & H);exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,from0,to0;exact(conj T(conj J H)). }
destruct Layout as(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals).
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

destruct(evaluate_invariants _ _ _ _ Launch)as(Dt & _ & Bt & _).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Started:G final).
2:{ refine(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room final t
(YP _ _ _ _ Run Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(YgQ0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns sel Owned Room entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ CutTime(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(Ybji en en entry cm _ _ _ _ _ _ _ _ _ _ _ _ Me eq_refl Di Bi At Keys Older Args Rows T J)
as(_ & Te & Je & sender & recipient & From & To & A & C).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:G p).
{ refine(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room en p Me
(eq_trans(f_equal(@memaddrs 64 _)E)Di) (eq_trans(f_equal(@be 64 _)E)Bi)_ _ Init).
- intros key I;rewrite(f_equal globals E:globals p=globals entry);exact(Keys key I).
- intros a B;rewrite(f_equal memory E:memory p=memory entry);apply Older;lia. }
destruct Seed as(_ & item & ad & inner & (Placed & Cache) & _).
destruct(YkR en ws bs item(proj1 Cache)Placed)as(_ & Bound).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry),Globals by(cbn;tauto);exact World. }
assert(Act:YD p child)by(change(YD(Yl p)child);now rewrite E).
rewrite Body in TimeP;cbn[snd]in TimeP.
pose proof Bounds as(BL & LB & BA & AT & AF).
refine(YgQZ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel
(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned Room input ctxt s0 k p z child(cr+n2w 103)%w lower r ws
D Visit Act Fr ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High;exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals E).
exact(YgQ1 buf cell dir floor packet stop owns sel input ctxt s0 k lower p r z child cm
bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit
(ex_intro _ o(conj Out(Yn _ _ _ _ _ _ Origin(Yn _ _ _ _ _ _ At Pro))))
Nib Sp Pl Bounds Room Cover Incl Initial Body TimeP Act Fr(eq_trans(Cells _ _)Ptr)
(Yeb entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)Te)
ltac:(now rewrite H) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgF entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)).
Qed.
End TrackCache.
End Qcw1.

Module Qcw2.
Import QPb.
Import QbPT Qb5a QbK4 Qbu Qxq.
Import QhC QyJ QST QR1 QeD Qas Qkg Qcj QT QeJ QaK Qbg Qcc QaE Qgx QbQ QaD QaV Qte QQ QbZ QbS Qab Qai QcO QJ Qac QVW Qxi QKD QUe Qiv Qaa QaG QmP QN QdY QG Qj3 Qad Qbl Qjh Qaw Qae.
Import Q5W.
Import QbZt QbZu QbZv Qia Qjp.
Import QbD9 QbK2 Qbsi QbK3 Qu5 QdI QdZ QbC QaA.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YkDZ input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
Ygo start Yz s ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yab s ev ->Y7 s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,sel b len ->X b len) ->
(forall en mid,
reached Yz s Ybm en ->lower<=clock mid ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
YWx en en bs tx msg fence first ->YaI7 en mid rec ->
Yaw en ev rec ->Y7 en ->Yn5 en ev rec ->
Layout en ->G en ->G mid /\Yce mid) ->
G t /\Yce t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_ & _ & Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Journal InX Push.
pose proof Origin as(out & O & Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:Y7 h)by(change(Y7(Yl h));rewrite Eq;exact Arena).
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YeYZ cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Buf Ah Arena Incl Room
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2 Targ InX)as Prefix.
refine(YkDY cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time ltac:(tauto)Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & R & L);exact(conj Bank(conj Q R)).
- intros pre v en mid val E(tgt & Path0)Data0 Ret Reach Act Same0 Call End Args Live(Q & Reg).
pose proof(proj2(proj2(proj2(Prefix pre None E I))))as LogEq.
pose proof(eq_trans Data0(eq_sym Same0))as Data.
pose proof Live as((Ex & Obs) & _).
pose proof(Yei pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yn5 en ev rec).
{ intros p Cell;apply(YM9 s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yj s ev 88=panSem.Word p). rewrite <-(f_equal(fun x=>Yj x ev 88)Eq:Yj h ev 88=Yj s ev 88),<-LogEq.
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaK en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yo4 s en ev rec _ _ Chain(proj1(Ypi _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(Ga:Y7 en).
{ unfold Y7,YaL;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)). }
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
destruct(YeY7 input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal h Hit Eq pre E(proj2(proj1 Reg)))as(Tables & LogName & Key).
assert(Knd:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YYh h pre v en ev f0 tgt bs tx msg fence first Knd(path_mapped _ _ _ _ Ms Hit)Fr Ev Path0 Data0 Args Key)
as(sender & recipient & From & To & Sender & Recipient).
pose proof(eq_trans Same0(eq_sym Data0))as Same.
destruct(evaluate_invariants _ _ _ _ E)as(D0 & _ & B & _).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx msg fence first addr _ K).
intros other R.
refine(Yiz pre en bs tx msg fence first other R _ _ _ _).
- rewrite D0;exact(YbN _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybu en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbN _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:YWx en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
assert(Heap:Yk5 pre en).
{ refine(conj(f_equal snd Same)(conj _(conj _ _))).
- rewrite D0;exact(YbN _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst Same:memory en=memory pre). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ St Ga Log
(YzH cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Heap Q)
(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre en
(YP _ _ _ _ E(path_mapped _ _ _ _ Ms Hit))Heap Reg)).
refine(Ybh7 en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Log _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End Qcw2.

Module Qcmd.
Import Q5W.
Import QbZt QbZu QbZv Qia Qjp.
Import QbD9 QbK2 Qbsi QbK3 Qu5 QdI QdZ QbC QaA.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YkEb input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
Ygo start Yz s ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yab s ev ->Y7 s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
G t /\Yce t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_ & _ & Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out & O & Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:Y7 h)by(change(Y7(Yl h));rewrite Eq;exact Arena).
assert(Bh:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YkEf cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Bh Ah Arena Incl Room
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2)as Prefix.
refine(YkEa cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time Kind Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & R & L);exact(conj Bank(conj(conj Q R)L)).
- intros pre en mid E Data At Args Launch Live(Q & Reg)LogEq Ret Fin.
pose proof Live as((Ex & Obs) & _).
pose proof(Yei pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yn5 en ev rec).
{ intros p Cell;apply(YM9 s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yj s ev 88=panSem.Word p). rewrite <-(f_equal(fun x=>Yj x ev 88)Eq:Yj h ev 88=Yj s ev 88),<-LogEq.
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaK en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yo4 s en ev rec _ _ Chain(proj1(Ypi _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
exact(YkEd cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D(Yn _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N(proj1 Work)ltac:(lia) (fun b len W=>Cover b len(or_introl W))Q Reg).
Qed.
End TrackCache.
End Qcmd.

Module QdIv.
Import Qad.
Import QaJp.
Import QccI Qbe6 Qmk QmO QaCS QcU QcC QaRR Qcf QsK QJt Qbgi QaxV Qew Qah QbM QbC Qap.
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
Import QjY QaCM QaIs QbOD Qas QY QT QU QcK QZ QaD QQ QbS Qab Qao QJ Qsv QnA QN Qar Qa3 Qae.
Import QcMl Qbcw Qiv QbOE QaR QaA QX0 Qh5 QOR Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Context(cell dir:word 64)(floor:N)(packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun u:state 64 F=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau u.
Let Reads:=YeO dir(w2n arr+128)(w2n tx)X(F:=F).
Lemma YkDi(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
(forall p len,YR bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->G x ->Reads x ->Ya0 x ev rec ->
Step z /\G z /\Reads z /\Ya0 z ev rec.
Proof.
intros Sub Incl M B At Here En Run Old Reg Rx Stack.
destruct(YeyN o bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run Old)as(Post & Keep).
split;[exact Post|].
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.

assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(YgQE bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run S152 Hi
ltac:(now rewrite Bytes)BsO TxO FenceO(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl(conj(proj1 Reg)(conj(proj2 Reg)(YMX x dir _ _ X owns Incl Rx)))))as(Rz & Lz & _).
split;[exact(conj Rz Lz)|].
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)X y z Mx(Ym8 _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+ intros q H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Y9X(Yh guestFn_warm_address)y z hp(Some(panSem.Return v))
ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top & Pt & _ & Grow & _).
exists top;auto.
+ refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ intros p len O _ _ q Cell;exact(Keep p len q O Cell).
- refine(Yalv y z ev rec scratchStart Fr Pf _
(QJt.warm_address_above y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run) (YhF x y ev rec eq_refl Stack)).
intros k In.
destruct(YbAW y z ev a _ v Fr Mx Act S168 Key Run)
as[Same|(entry & fin & ret & Start & End & T & K & V & SetCall)].
+ now rewrite(f_equal(@globals 64 _)Same:globals z=globals y).
+ rewrite(f_equal(@globals 64 _)End:globals z=globals fin).
assert(C:code entry=Yi)by exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx)).
rewrite(YUD entry fin _ C SetCall k In).
now rewrite(f_equal(@globals 64 _)Start:globals entry=globals y).
Qed.
End Warm.
End QdIv.

Module QdIw.
Import QbS.
Import Qcl9 QaRR.

Import QaG.
Import Qb40 QbXX.
Import QccN QaJp QmO Qcm Qew Qah QbM Qad Qnl QaDn.
Import QeD QajX QQC Qfq Qan QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QafT QUk QW4 Qaa QaR QN Qaq QkW QacP QG Qae.
Import Qa5Z Qbl9 QYy Qu5 QaA QbC Qas QcU QcC QdZ QaCS QnF Qni QBl Qaz QfR Qcf QaV QdI Qac Qb8.

Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QhC QaZ8 QJ3 QeD Qb9 Qiw Qas QT QU Qan QaK Qaj QaD Qhk QQ Qa6 Qsk Qn5 Qab Qai Qao QJ Qcn Qac Qsv Q0T Qnu Qaa QN Qa3 QG.
Import QclT QafT QaKP QaUJ Qiv QOR QaR Qvr.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YkDn input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->Ycx bs tx msg fence first o ev ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygo start main sys ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
C x ->G x ->R x ->Ya0 x ev rec ->C z /\G z /\R z /\Ya0 z ev rec.

Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound G R(out & Init & Origin)Nib Sp Pl Bounds GapKey Room Cover Old Reg Covered Stack.
destruct(history_destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old)as(Post & Keep).
split;[exact Post|].
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(Y8K input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.

pose proof Bounds as(_ & JB & BA & AT & AF).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Visit.
assert(O:Ygo start(Yh guestFn_get_account)y)
by(exists out;exact(conj Init(Yn _ _ _ _ _ _ Origin Path))).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
assert(K:Ycv bs tx msg fence first y key).
{ destruct Key as[Sep|New];[now left|right]. exact(Yb2 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New). }
split.
- destruct K as[Sep|Created].
+ refine(YdD1 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A _(proj1 Gy)(proj2 Gy)).
intros call dst Rc Lc Slot.
exact(Yc8Y call bs pl rows n bo arr tx log builder msg fence first dst key
(Yd8 call bs tx msg fence first _ owns Rc(fun p len H=>Cover p len(or_introl H)))Lc GapKey Slot Sep).
+ exact(YekF input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A Created(proj1 Gy)(proj2 Gy)).
- split.
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(Yhk(Yh guestFn_get_account)y z(w2n hp)_(proj1 Mx)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yh guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
* intros base len Own High _ watch Cell;apply Keep;split;[unfold YA in Cell;lia|exists base,len;auto].
+ destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Stack as(_ & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Top).
pose proof(proj1 I)as Live.
pose proof(proj2(proj2 I))as Reads.
pose proof(YvE bs tx msg fence first y key K Reads)as Query.
assert(Phase:YFw true y tx key).
{ destruct Query as[[L|H]|[R0 _]].
- left;right;exact(Yav7 y bs pl rows n bo arr tx log builder msg fence first key Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R0. }
refine(Yalv y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YhF x y ev rec eq_refl Stack)).
* intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exact(Ysn y z _(proj1 Mx)Run _(or_introl eq_refl)).
-- exact(Ysn y z _(proj1 Mx)Run _(or_intror(or_introl eq_refl))).
-- exact(Ysn y z _(proj1 Mx)Run _(or_intror(or_intror(or_introl eq_refl)))).
-- exact(Ysn y z _(proj1 Mx)Run _(or_intror(or_intror(or_intror eq_refl)))).
-- pose proof(YJO y z sp v Mx Ptr Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Ptr].
* intros q Big;exact(YHS input ctxt s0 k y z v q sp lower bs pl rows n bo arr tx log builder msg fence first
D Visit Live key Phase A Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)Big)U P Run Bound).
Qed.
End QdIw.

Module QdIx.
Import QbS.
Import Qcl9 QaRR.

Import QaG.
Import Qb40 QbXX.
Import QccN QaJp QmO Qcm Qew Qah QbM Qad Qnl QaDn.
Import QeD QajX QQC Qfq Qan QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QafT QUk QW4 Qaa QaR QN Qaq QkW QacP QG Qae.
Import Qa5Z Qbl9 QYy Qu5 QaA QbC Qas QcU QcC QdZ QaCS QnF Qni QBl Qaz QfR Qcf QaV QdI Qac Qb8.

Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QhC QaZ8 QJ3 QeD Qb9 Qiw Qas QT QU Qan QaK Qaj QaD Qhk QQ Qa6 Qsk Qn5 Qab Qai Qao QJ Qcn Qac Qsv Q0T Qnu Qaa QN Qa3 QG.
Import QclT QafT QaKP QaUJ Qiv QOR QaR Qvr.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Import QJn QjY QJu QE0 QTC QS3 QeD Qb9 Qiw Qht QeH Qas QT Qah QU Qau Qan QaK QaU Qaj Qba Qnl QaD Qzu Qb4 Qbk QQ Qa6 Qab Qai Qc8 Qaf Qs2 QJ Qcn Qac Qao Qag Qsv QQS QS4 Qaa QN QdY Qa3 QG Qaz Qby.
Import QNS.
Import QccH Qiv QcH Qaq QaR Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).

Import QcwS Qc7O Qbgo QbwF QcbV Qar Qdd.
Theorem YkDo input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->
reached QG.entry_call boot main s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybt s log ->Ya0 s ev rec ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygo boot main s ->Ya9 boot pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->Ya0 x ev rec ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\Ya0 z ev rec.
Proof.
intros D boot main builder Work Sys U P Before After M Fetch B Loc Order Floor Time Init(Journal & Cap)AtStart G R(out & Out & Origin)Nib Sp Pl Bounds GapKey Room Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
pose proof Bounds as(_ & JB & BA & AT & AF).
assert(Words:forall base len watch,X base len ->YA base len watch ->
w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros base len watch O C Above End.
exact(Yi4P input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work O C ltac:(lia)ltac:(destruct C;lia)Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split.
{ destruct Covered as(hp & parts & records & zones & index & H & Seed & Read).
destruct(Read(Yv index)88(or_intror(or_introl(conj eq_refl eq_refl))))as(O & Lo & Hi).
exact(proj1(Words _ _(Yv index)O ltac:(unfold YA;lia)Lo Hi)). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeb s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YasQ input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
assert(Cx:FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbC))).
{ assert(Keep:keeps_key(strlit "journal_cap")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj2 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal_cap"))Eq)Cap). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Seg.
pose proof(Yn _ _ _ _ _ _ Sys Seg)as Visit.
pose proof(YgF x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)as Sy.
split.
{ pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
exact(Yitf input ctxt initial k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key(ev+n2w 240)%w
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(Yn _ _ _ _ _ _ Origin Seg)))Visit Room Cover
eq_refl eq_refl Sy RR(conj Jx Cx)Bounds GapKey(proj1 Gy)Call Bound(proj2 Gy)). }
split.
+ destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(Yhk(Yh guestFn_move_ether)y z(w2n hp)_(proj1 Mx)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Call)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yh guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
* intros base len Own High End watch Cell;exact(proj2(Words base len watch Own Cell High End)).
+ destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Stack as(_ & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _).
pose proof AtStart as(_ & _ & _ & b0 & ht0 & cap0 & fp0 & sp0 & _ & _ & _ & _ & _ & _ & _ & P0 & F0 & _ & Le & Top).
destruct(YgNm input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w
D U P Visit Call Bound(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl Sy RR)as(_ & _ & _ & _ & High).
refine(Yalv y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YhF x y ev rec eq_refl Stack)).
* intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply(Ygqo y z _(proj1 Mx)Call);cbn[YeKf List.map List.In];tauto).
transitivity(Some(ValWord sp));[exact(Ygqp y z sp v Mx Ptr Call)|symmetry;exact Ptr].
* intros q Big;pose proof(N.le_trans _ _ _(proj1 Fr)Big)as Hi.
refine(High q Hi(YbFC input ctxt initial k h q lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi _ move y z _ Into Call Bound)).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exists fp0,sp0;repeat split;try assumption;lia.
Qed.
End QdIx.

Module Qc7S.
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
Theorem YgQR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm sel:
mapped s ->YFq s bs tx msg fence first hp old fresh warm owns ->
Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yau s ->YeO dir(w2n arr+128) (w2n tx)sel s ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory s a) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau t /\YeO dir(w2n arr+128) (w2n tx)sel t.
Proof.
intros M Layout(_ & Cat)Links C0 End Al Grow Keys Dom Byte Keep Low.
pose proof C0 as(h & parts & records & zones & ix & Ptr & Frozen & Span).
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+ refine(Yb16 s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
+ refine(YbrU s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;apply Low;pose proof(Span b len P)as(_ & _ & Hi).
unfold YA in C;lia.
- split;[exact(Ya7e s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links)|].
refine(YLf dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+ intros h0 P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as <-;exists top;exact(conj End(proj1 Grow)).
+ cbn;tauto.
+ cbn;tauto.
+ intros base len Own High Hi watch Cell;apply Low;unfold YA in Cell;lia.
Qed.
End Qc7S.

Module QdIy.
Import Qc7S.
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

Import Qa90 QaJp QaCS QcwU QaKg QbzA Qcf QaRR QbPc.
Import Qig QcH Qaht Qcur QbeE QaFT QcaT QbOX QbzR QaBF Q1H Qa63 Qvg Qas QY QT Qah Qa2 Qap Qf7 QaE QaD QdL QQ Qab QJ QmP QN Qaq QG Qad.
Import QZ Qtj Qbt0 QaCL QbM QlT Qeu QtA.
Import QbDp Qpa.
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
Import QjY QHw QayS QaE7 Qax4 QaA9 QeD Qb9 QGm Qiw Qas QY QT Qah Qce Qan QoU QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai QJ Qsv QQS Qccv Qaa QN Qaq QdY Qar Qa3 QG.
Import Qa3m Qiv QaCL QbzR Qa8w Qac Qao QaR Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YkDm input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
Yjs s bs tx msg fence first ev ->
YZ s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->

reached QG.entry_call boot main s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
(forall p len,YR bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->Ya0 x ev rec ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\Ya0 z ev rec.
Proof.
intros D boot main builder Res R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G R Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros watch End;exact(Yi4O input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(YacG input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.

pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Yb1 s y bs tx msg fence first).
{ intros X0 RT;exact(Ya1 x y _ _ _ _ _ eq_refl X0(proj1(Rel X0 RT))). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as((Runtime & Cat) & Links).
destruct Runtime as(hp & old & fresh & warm & Layout).
pose proof Layout as(H & Align & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tr & Wm & Gr & ND & Bounds).
assert(Lay:Yf5 y bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(conj H(conj Align(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wm _))))))))))))).
split;[split;[|exact(proj2 Gr)]|split;[exact ND|intros p len O;exact(Bounds p len(Cover p len O))]].
intros r I;destruct(proj1 Gr r I)as(Ready & Apart).
exact(conj Ready(fun b1 len p bytes O=>Apart b1 len p bytes(Cover b1 len O))). }
destruct(Y9r y z _ hp v(or_introl eq_refl)Mx H Align Lim Call)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals z)key=FLOOKUP(globals y)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with |- FLOOKUP _ ?key=_ =>
exact(YbD _ _(Ybw key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end. }
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory z a=memory y a).
{ intros a0 Cell;exact(YcO9 input ctxt initial k s y z ev rec l hp v a0 bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M0 Visit Fr Ev Ex Packet Slot Header After Res Pre Lay(or_introl Cell)Call). }
destruct(YgQR y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp top old fresh warm X
Mx Layout(proj1(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg))
Links(Ym8 dir(w2n arr+128) (w2n tx)X x y eq_refl Covered)Pt Al Span Keys Dom Byte Keep
(fun p H0=>proj2(Words p H0)))as(Gz & Lz & Rz).
split;[exact(conj Gz Lz)|split;[exact Rz|]].
- refine(Yalv y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YhF x y ev rec eq_refl Stack)).
+ intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with |- FLOOKUP _ ?key=_ =>
exact(YbD _ _(Ybw key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end.
+ intros a0 Above;exact(YbqV input ctxt initial k y z ev hp v a0 D M0 Visit Fr Ex H Lim
(or_intror(N.le_trans _ _ _(proj1 Fr)Above)) (Yhmf s x ev rec a0 Packet Fr Header Above)Call).
Qed.
End QdIy.

Module QdIz.
Import QbM.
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
Import Qay7 QaEg QHw Qb9 Qa8w QON QCq QdP QcA QY QT QU QBm QTi Q9D Qxo Qyr Qce Qqa QZ Qap Qf7 QaE QBT Q8s QQ Qh3 Qab Qbq Qao QJ QeX QjA QSr QN QwF QhU Qa3 QcZ Qhz Qad Qam Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbDj Qc7S Qcf QaRR QmO QcU QcC QbPc Qah Qa2 Qeb QaE.
Import ListNotations.
Theorem YkDe {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret pl rows n bo arr log buf cell dir floor owns packet bytes sel:
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yj s ev 136=Word tab ->Yrn tab ok on oo ev stride oc ->
Ymt s tab ok on oo oc size stride ->
w2n rec+104<=w2n oo ->Qay7.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,YOS s tab a ->memory x a=memory s a) ->
mapped x ->Yf4 x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
Yb1 s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau u in
let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=F)in
YG ev ->G x ->Read x ->Ya0 x ev rec ->G t /\Read t /\Ya0 t ev rec.
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M(h & P & Lo & Max & A)T K V Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(Yc7 x h z P Z)as Id;subst z.
assert(Rx:Ymt x tab ok on oo oc size stride).
{ apply(YSZ s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & Bound & _);pose proof(Yc7 s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(YF6(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(YYJ x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q & Q & Al);rewrite Pt in Q;injection Q as <-.
intros Pre Low G Read Fr((Tables & Cat) & Links)C0 Stack.
pose proof Tables as(h0 & old & fresh & warm & Layout).
pose proof(Yc7 x h h0 P(proj1 Layout))as Eq0;subst h0.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Keys:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals x)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with |- FLOOKUP _ ?name=_ =>
exact(YbD _ _(Ybw name 10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end. }
assert(Post:Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau t /\Read t).
{ refine(YgQR x t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes h top old fresh warm sel
M Layout(conj Tables Cat)Links C0 Pt Al(conj More Cap)Keys D Byte _ Low).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & W & Gr & _).
intros a A0.
assert(Fz:YaOb x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(Ybfc x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(YaUJ x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(YfNP s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R(N.le_trans _ _ _ Bound Max)Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
}
destruct Post as(Reg & L & New).
split;[exact(conj Reg L)|split;[exact New|]].
refine(Yalv x t ev rec(w2n ev)Fr(N.le_refl _)_ _ Stack).
- intros nm[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with |- FLOOKUP _ ?name=_ =>
exact(YbD _ _(Ybw name 10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end.
- intros p Big;refine(YaqO x t tab ok on oo key p oc size stride value ret Rx M T K V Run(N.le_trans _ _ _(proj1 Fr)Big)_).
destruct Order as(Floor & O & N & Kt & Tab);unfold YEm,Ysv;lia.
Qed.
End QdIz.

Module QdIA.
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
Import Qay7 QaEg QHw Qb9 Qa8w QON QCq QdP QcA QY QT QU QBm QTi Q9D Qxo Qyr Qce Qqa QZ Qap Qf7 QaE QBT Q8s QQ Qh3 Qab Qbq Qao QJ QeX QjA QSr QN QwF QhU Qa3 QcZ Qhz Qad Qam Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QdIz Qcf QmO QcU QcC QaCS QcwT.
Import QjY QaH2 QHw QayS QaE7 Qax4 QaA9 QaFF QeD Qb9 QGm Qa8w Qiw Qas QY QT Qah Qce Qan QoU QaK Qf7 QaE Qaj QaKk QaD QQ Qa6 QbS Qab Qai QJ QcMk QQS Qaa QmP QN Qaq QdY Qar Qa3 QG.
Import Qc7u Qiv QbDj Qsv Qac Qao QaR Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YkDd(s h x t:S)ev rec tail bs tx msg fence first hp site args body ls rt ret pl rows n bo arr log buf cell dir floor owns packet(stop:word 64)sel:
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
Qay7.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Yb1 s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
G x ->Read x ->Ya0 x ev rec ->G t /\Read t /\Ya0 t ev rec.
Proof.
intros M Ev Fr Res H Msg Tx(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.
intros Pre Low G Read Reg Covered Stack.
exact(YkDe s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret
pl rows n bo arr log buf cell dir floor owns packet(w2n stop-w2n packet)sel
Res H Msg Tx Pub Order R BoundRec Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run
(YeA s x y _ _ _ _ _ Pre(Ya1 x y _ _ _ _ _ eq_refl))Low Fr
(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(Ym8 dir(w2n arr+128) (w2n tx)sel x y eq_refl Covered)(YhF x y ev rec eq_refl Stack)).
Qed.

Theorem YkDl input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
Yjs s bs tx msg fence first ev ->
YZ s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->

reached QG.entry_call boot main s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->Ya0 x ev rec ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\Ya0 z ev rec.
Proof.
intros D boot main builder Log R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G Read.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros watch End;exact(Yi4N input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre own0 Rtmp.
refine(Yiz u w bs tx msg fence first own0(Pre own0 Rtmp)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path own0 Rtmp.
exact(proj1(YacG input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path own0 Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Yav9 input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YYt input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
exact(YkDd s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
pl rows n bo arr log buf cell dir floor owns packet stop X
Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call Prev(fun p H0=>proj2(Words p H0))
Reg Covered Stack).
Qed.
End QdIA.

Module QdIB.
Import QHw QbGk Qh1 Qj6 QeO Qac QaF QZ QY QaJ.
Import QaFS Qcag QbS5 Qcf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QPb QaYP QaPe Qiw QT Qah Qce Qap QbV QaV Qbr QBT Qqw QQ QbZ QeV Qab Qd7 Qag Qao QJ Qis Qaa QN Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma Yis0 {F}(h x z:state 64 F)ev rec q r:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YG ev ->
YO2 q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaU r ->Ya0 x ev rec ->Ya0 z ev rec.
Proof.
intros C Ev(Lo & Hi & _)Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z r(YcV _ _ _ _ C At)Run)as Eq.
exact(YhF x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(Ybzm x z ev rec(proj2(Ybi _ _ _ _ Run))_ Live).
intros j J;unfold QY.Yj.
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem YisX {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
(forall x y,mapped x ->Yk5 x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YLi ->
lreach opcode h site x ->YJ site f args ->P x ->Ya0 x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z /\Ya0 z ev rec) ->
P h ->Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t /\Ya0 t ev rec.
Proof.
intros M Ev Fr Move Write Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs L))Ev). }
refine(YEG opcode h(fun u=>P u /\Ya0 u ev rec)YO2 YDh M _ _ _ destruct_checked r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px & Sx);split;[|exact(YhF x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px & Sx)Body Flow.
split;[|exact(Yis0 h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YaUS h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px & Sx)En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YDh in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|exact(YhF x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ split;[|exact(Ydam x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(Y6K x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+ apply bool_decide_spec in Mask;subst f.
split;[exact(Move x z Mx(YW9 x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)Px)|].
destruct(YcG x z(strlit "to_address_masked")args body ls rt o(proj1 Mx)
ltac:(vm_compute;reflexivity)En Body Flow)as(v & ->).
assert(Look:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Look)as ->.
pose proof Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi.
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx) (Active site x L)
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(G & W).
refine(Ybzm x z ev rec G _ Sx).
intros j J;unfold QY.Yj;apply W;left;cbn[List.In]in J.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YaqR f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End QdIB.

Module QdIC.
Import QdIB QHw.
Import Qcf.
Import Qab.
Import QaG QaA Qcmc.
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
Import QayB Qa9B QvN QaJU Qatz QaBX QaFS QaCn QaGd QDP Qas QT Qce Qap QaD QaV QBT QQ Qa6 Qao QJ Qiv Qw4 QN Qa3 Qaz Qby Qae.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import Qni QnF QbZg QccK QaCS QaJp QmO Qas QcU QcC QdI QbC Qad Qae Qac Qaq.

Import Qbn2 Qa6N Qub QPb.
Theorem YkDh(h t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
let I:=fun x=>YiP x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G x /\Read x in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->mapped h ->YG ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall site f args x body ls rt v z,List.In f YLi ->
lreach opcode h site x ->YJ site f args ->I x ->Ya0 x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z /\Ya0 z ev rec) ->
I h ->Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t /\Ya0 t ev rec.
Proof.
intros builder G Read I Sub Room M Fr Before After Writers Init Stack Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(YadO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YLf dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_ & Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->Yk5 x y ->I x ->I y).
{ intros x y Mx Op(Pre & Rx & C).
pose proof Op as(Gl & D & B & W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry & Cy).
exact(conj(YCr x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
exact(YisX h t ev rec I r lower M(proj1 Stack)Fr Move Writers Init Stack Run Good Time).
Qed.
End QdIC.

Module QccR.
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
Import QjY QHw QayS QaE7 Qax4 QaA9 QeD Qb9 QGm Qiw Qas QY QT Qah Qce Qan QoU QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai QJ Qsv QQS Qccv Qaa QN Qaq QdY Qar Qa3 QG.
Import Qa3m Qiv QaCL QbzR Qa8w Qac Qao QaR Qad.
Import QbKW QcwS QccI Qb40 Qcl9 QcwT QcwU Qcn Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).

Import QdIv Qc7Q QdIw QdIx QdIy QdIA QdIC Qu5 QdZ QdI QmO QcU QcC QbC QaA QbS Qcf QaV Qaz QHw.
Theorem YkDk input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->
reached QG.entry_call boot main s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybt s log ->Ya0 s ev rec ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygo boot main s ->Ya9 boot pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->
Yjs s bs tx msg fence first ev ->
YZ s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->
forall h t r,reached main s opcode h ->Yl h=Yl s ->
YiP h bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G h ->R h ->Ya0 h ev rec ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
G t /\Ya0 t ev rec.
Proof.
intros D boot main builder Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start G R Out Nib Sp Pl Bounds Gap Room Sub Incl Res R0 Pack.
intros h t r Hit Eq Seed Gh Rh Sh Run Good Cut.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
assert(Base:forall p len,YR bs pl rows n bo arr tx log builder fence first p len ->owns p len)
by(intros p len O;exact(Sub p len(or_introl O))).
refine((fun result=>conj(proj1(proj2(proj1 result)))(proj2 result))
(YkDh h t ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns X
Sub Room Mh Fr Before After _(conj Seed(conj Gh Rh))Sh Run Good Cut)).
intros site f args x body ls rt v z Name At Here(Old & Reg & Covered)Stack En Call Bound.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(YkDi s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After cell dir floor packet(w2n stop-w2n packet)owns
h x z root stack ev rec tail l a b site args body ls rt v Base Incl Mh Bh At Here En Call Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YkDj input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YkDn input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YkDo input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start Out Nib Sp Pl Bounds Gap Room Sub
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YkDm input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)Base
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YkDl input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
Qed.
End QccR.

Module QbUh.
Import QcK9 QcLa Qb4v QaK Qcac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaKE QcsG QaTb QaS8 QaYJ QaSw QaS7 QT Qij QQ Qab Qai QcL Qh7 QXN Qao QJ QaW Qcn QNg Qaa QN Qa3 QG Qbzu Qanc QbaX Qad QJW Qaw Qae QcX.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Theorem YfQ5 input ctxt s0 k sys s h lower ws item x z v sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s h ->w2n h<=w2n Yy ->YbR s h ws item ->
lower<=clock(snd(evaluate(Yck,s))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
reached Yck s YIa x ->Yll sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(YIa,x)=(Some(panSem.Return v),z) ->Yuy x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(Yn _ _ _ _ _ _ Sys Pre)as H.
pose proof(Yn _ _ _ _ _ _ H At)as RootX.
pose proof(Yn _ _ _ _ _ _ Pre At)as Visit.
pose proof(YaN _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(Yfkg x z floor sp v(path_mapped _ _ _ _ M RootX)Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(Yac _ _ _ _ L)as LocalSite.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaN _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:Ya8P site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(YkX Ya8P start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
- assert(Trie:Ydbl x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H Site))as My.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qh7.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(Yn _ _ _ _ _ _ H Call)as Path.
destruct(Yeo8 input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp & Heap & Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:Y7 e).
{ refine(YkX Yafi start e Yvb lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:Yo e h0)by exact(proj1 Pt).
unfold Yo in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(Yfbo e zz hp fp sp ws item val(path_mapped _ _ _ _ M Path)
Pt O WS Ready Body a(N.le_trans _ _ _ Low Big)). }
pose proof(Yaum input ctxt s0 k x floor D RootX High
(YfQT input ctxt s0 k sys x z sp lower v bs floor
D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+ exact(Writers q y f inputs body local sh u rv L Call(or_introl Root)Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_introl Read))Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_intror Hash))Entry Body).
+ intros a A;exact(YfQ9 input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
Visit Bs Limit q y L Entry Body a(N.le_trans _ _ _ High A)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbe QcY7 QaYJ QaQ7 QT FirstDirectRows Qij QQ Qab Qai Qd7 Qh7 QXN QJ Qcn Qag Qd1 Qis QNg Qaa QN Qa3 QG Qad QJW Qae QcX.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Import HostMemory.
Import ListNotations.
Theorem YfQ4 input ctxt s0 k sys s h lower ws item t ret sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s h ->w2n h<=w2n Yy ->YbR s h ws item ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
Yll sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yuy s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Yuy s x floor).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(YaAd Yck s P Same YdbQ _ Ms(proj1 Yd0D)
_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(YcV _ _ _ _(proj1 Ms)L)as C.
rewrite <-(H a High).
unfold YdbQ in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(YcG x z(strlit "ws_get_storage")args b ls rt r C ltac:(vm_compute;reflexivity)En Body Flow)as(v & ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YIa,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(YcbP s x Yck sp site Ms Ptr(proj2 Yd0D)L)as K.
exact(YfQ5 input ctxt s0 k sys s h lower ws item(set_locals ls(dec_clock x))z v sp floor bs
D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time)Bs Limit
(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(Qh7.call_child _ _ _ _ _ _ _ Here En))K Low Bound Body a High).
Qed.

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
Import QJf QjB QGw Qbdr Qh0 QciI QvN Qa24 QaSB Qtj QaZ5 Q84 QbeH QbeG Qb9 Qpa Q8L QaRR QCE Q8u QcGD Qcac QaLN QbOR Qaqv Qas QT Qa2 QU FirstDirectRows Qan Qp7 Qap Qaj QaD Qlj QQ Qa6 Qab Qai QhJ Qcf QXN QfO QJ QaW Qcn QfY Qac QNg Qaa QaG QN Qar QG Qaz QaUy Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YfQN input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yck before ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
YG ev ->Ya0 mark ev rec ->mapped mark ->
Yak mark bs pl rows n bo arr tx log builder msg fence first ->
YbB mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi mark bs addr ->Ya mark(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
Yl before=Yl marked ->
evaluate(Yck,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
Ya0 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YeIx mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(YpM marked before ev rec Next Live)as Sb.
pose proof Sb as(_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
refine(Yalv before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(Yfbm before done_ top v(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YfQ4 input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.

Theorem Yiwu input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
YG ev ->Ya0 c ev rec ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya0 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YpM c t ev rec Frame Live).
- apply(YpM done_ t ev rec Exit).
pose proof(YaN _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YfQN input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr
(YpM c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yhx c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yhy c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry)
(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End QbUh.

Module QdID.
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
Import lemmas.
Import alignment.
Import asm.
Import QaA QayB Qamw QJf QjB QaLP Qa6Q QaUw Qbpm QaAn Qtj QaV2 Qbh6 Q84 Qb9 Qpa QaRR QCE Qbt4 QaWS QaGd QaDt QbeA QbKg QahW QaQ8 QaV5 Qas QY QT QzQ QU Qbd QlY Qdl FirstDirectRows QqH Qqa Qt5 Qan Qp7 Qap Qij QaD QsK QQ Qa6 Qab Qbn Qcf QJ Qac Qh5 Qayq QN Qaq Qar Qa3 Qaz Qby QDy QHF QaxV Qad Qcd Qav Qaeo Qae.
Import QaR.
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
Import Qamw QJf QjB QaZ7 QctB QbOv QahW QctC Quw QaQ8 QY QT QzQ QU Qbd Qdl FirstDirectRows Qt5 QZ Qij QQ Qa6 Qsk Q0P Qac QaG QN Qa3 Qaz Qby QDy QaO Qeu QaT Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YjtV {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
YbT c tx ->YfO c tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
(forall ev rec,YG ev ->Ya0 c ev rec ->Ya0 mid ev rec) /\
Ya mid(strlit "addr")addr /\Ygi mid bs addr /\
YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
Yak mid bs pl rows n bo arr tx log builder msg fence first /\
Yj mid msg 32=Yj c msg 32 /\YfO mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Mark))). }
pose proof(YbZR c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yalv c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+ intros key I.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qt5.YaHK)as ->.
exact(eq_trans(YUD(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I)
(f_equal(fun gs=>FLOOKUP gs key)G1)).
+ intros a High;exact(eq_trans(YcAP x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
+ pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(Yaz0 c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yhx c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
split;[exact(YaSj x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(Yhx z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YarJ c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
assert(Fx:YbT x1 tx).
{ apply(Yhg c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & Top & Fit0 & _).
unfold Yj;apply U1;right;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
split;[exact(YeFJ x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark)|].
destruct(YdZQ x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)
Rx Fx Lx(proj2 Order)Mx(YaS _ _ _)Mark)as(Rm & Same & Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
End QdID.

Module Qb5b.
Import FirstDirectRows.
Import QaO.
Import QbUh QdID QaK QcC Q84 QaG.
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
Import Qtj Qpa QCE Qbt4 QahW QcGf Qa4i Qas QT QU Qp7 QaD QQ Qa6 Qsk Qab QXN QfO QJ Qac QN Qa3 Qaz Qby.
Import Q0P.
Import QaWS QjB QJf Qamw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QaSB QaAn Qap Qcf Qaa QG Qcn Qai Qae QaW.

Theorem YivL input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
YG ev ->Ya0 c ev rec ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->Yau c ->
evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya0 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack Addr Sk Order Cache Key Links Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
assert(RM:Yak c bs pl rows n bo arr tx log builder msg fence first)
by(exists hp,o,f,w;exact R).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(Links bs tx B T)as(Fields & Rows & _).
destruct(YjtV c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb
M Addr Sk Order RM Fields(conj(Rows(Build_record_table 24 52 56 32)ltac:(cbn;tauto)) (Rows(Build_record_table 56 20 24 8)ltac:(cbn;tauto)))Cache Key Run)
as(mid & last & L & End & Close & StackMid & A & Km & Cm & Rm & _).
apply(YpM last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YpM mid last ev rec Frame Live).
- apply(YpM done_ last ev rec Exit).
pose proof(YaN _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YfQN input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr
(YpM mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(Yhy mid mark _ _ _ _ _ _ _ _ _ _ _ _ Rm(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry)
(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))
(YcD mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yhx mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End Qb5b.

Module QdIE.
Import Qad.
Import QcC Qae QaG.
Import QaQL QaJp QmO Qbxz QdI QcU QaA QfR Qcm Qew Qah Qab QbM.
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
Import Qi7 Qavl QhC Qan5 Qb9 QaGe Qiw Qas QY QT Qan QaK Qap Qnl Qhk QQ Qsk Qn5 Qai Qao QJ Qcn QeR QaEK QaBJ Qiv Qw4 Qccu Qaa QaG QN Qa3 QG Qae.
Import Q2T QbgR.
Import Qcl6 QaD Qaq Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YkEI input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n kb+128<=w2n log ->
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YBt x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
(forall a len,YR bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->
YbH bs tx log bo arr floor ->
G x ->R x ->G z ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds Rx Reads Rz.
split.
{ exact(proj1(YdbB input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time
(Yd8 z bs tx msg fence first _ owns(proj1(proj1 Rz))Sub)Bundle)). }
split;[exact Rz|].
pose proof(history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle)as Hold.
destruct(YTt h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as Mx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr0 & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)X x z Mx Reads _ Dom Byte _ _ _).
- intros h0 H;unfold Yo in H,Ptr0;rewrite Ptr0 in H;injection H as <-.
destruct(Yhk(Yh guestFn_set_storage)s z(w2n hp)v(proj1 Mx)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr0(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(Yh guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- intros b len O Lo _ a WordAt;destruct Bounds as(_ & JB & BA & _);exact(Hold b len a O ltac:(lia)WordAt).
Qed.
End QdIE.

Module QdIF.
Import Qcam QbzE QaSB QbXX QcaO QbTS Qcf Qap.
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
Import QcH QhC Qh0 Qba7 Qbdq QvN QK8 Q4W Qb9 Qao2 QCE QaC7 Qas QT QU FirstDirectRows Qan Qp7 QoU QaK Qaj QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qcn QeR Qag QSZ Qcct Qi0 QeX Qnu Qaa QaG QaR QN Qaq Qar QG QaO QcC Qae.
Import QY.
Import QaBG Q90 QcwO Qvr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Import QccN QaJp QmO QaCS QdI QcU QaA QbC Qcm Qew Qah QbM Qad Qnl QaDn Qu5 QdZ Qaz.
Theorem YkE3 input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first prior address items target kb ret X sys
cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let C:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ybs s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
w2n kb+128<=w2n log ->w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YcL bs target \/Yb4 s bs tx msg fence first target) ->
Ygo start body s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
G s ->C s ->
(forall en fin,mapped en ->G en ->C en ->
Ybs en bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
Ya en(strlit "addr")target ->Ya en(strlit "key")kb ->Ya en(strlit "outer")address ->
(Yb4 en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(Yawd,en)=(Some(panSem.Return ret),fin) ->G fin) ->
G t /\ (forall ev rec,YG ev ->Ya0 s ev rec ->YDZ s ->Ya0 t ev rec).
Proof.
intros builder G C D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time
Query(out & Init & Origin)Nib Sp Pl Bounds Gap Space Sub Gs Cs Update.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Yhy s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybs x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(YcK s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target /\YeJ account bs target \/
YeR account tx 8 20 target /\YeR account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(YkJ account bs tx msg fence first target
(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)
(YdD s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after /\
(Yb4 en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yy<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YkJ account bs tx msg fence first target Ca
(YdD s account bs tx Entry Ix))as(Kp & Kb).
split.
{ exact(Yax1 input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Yb2 after en bs tx msg fence first target
(Ya1 after en bs tx msg fence first Frame)).
exact(Yb2 account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YaIP input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra & Pos).
destruct(Pass X(Ya1 s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcK after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
pose proof Bounds as(_ & JB & BA & _ & AF).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s account Entry Gs)as Ga.
assert(Next:G after).
{ refine(YdQ4 input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns account after v target
D U P Nib Sp Pl ltac:(lia)ltac:(lia)
(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Origin At)))
(Qaa.Yn _ _ _ _ _ _ Visit At)Read ltac:(lia)Space Sub Gap Arg _(proj1 Ga)(proj2 Ga)).
destruct Query as[Sep|Cr];[now left|right].
exact(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Cr). }
assert(Ca:C after).
{ pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(proj1(proj1 Ga))as(hp & os & fs & wm & Ptr & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)X account after Ma(Ym8 _ _ _ _ s account Entry Cs)_ Dom Byte _ _ _).
- intros h H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Yhk(Yh guestFn_get_account_optional)account after(w2n hp)v(proj1 Ma)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Read)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(Yh guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- intros base len Own High _ watch Cell;apply Keep;split;[unfold YA in Cell;lia|exists base,len;auto]. }
split.
2:{ intros ev rec Fr Stack Four.
assert(Live:Ya0 after ev rec).
{ pose proof(YpM s account ev rec Entry Stack)as LiveA.
destruct Mode as[(Phase & _)|(Resident & _)].
- exact(YcZN input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _ Visit At)Ta Phase Arg Fr LiveA U P Read ltac:(lia)).
- exact(Ye0F input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _ Visit At)Ta Resident Arg Fr LiveA U P Read ltac:(lia)). }
destruct(Ybjr en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret
Me(YCn en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)
B L Ad K Ox Tail)as(u & w & hp & outer & registry & count & Width2 & Shift & Mu & Ru & Au & Ku & Tu & Selected & Write & Final).
apply(YpM w t ev rec(eq_trans Exit Final)).
pose proof(YpM after u ev rec(eq_trans Shift Frame)Live)as StackU.
destruct Pos as[Created|Pos].
- exact(proj1(YekJ u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec
Mu Ru Selected L(Yb2 en u bs tx msg fence first target(Ya1 en u bs tx msg fence first Shift)Created)
Au Ku Tu(Width2(Width Four))Fr StackU Write)).
- exact(proj1(YcAU u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec
Mu Ru Selected L Pos Au Ku Tu(Width2(Width Four))Fr StackU Write)). }
refine(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns fin t Exit _).
exact(Update en fin Me(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns after en Frame Next)
(Ym8 _ _ _ _ after en Frame Ca)
(YCn en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)
Ad K Ox Pos Tail).
Qed.
End QdIF.

Module QdIG.
Import Qba Qcky.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA Qbnm Qbcj QbKi Qa9F QbaY QaOG QU QJB QLb Qp7 QaD QaWM QQ QbW QaG QaR QN Qaq Qar QCw Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Import QbM QdJ.
Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QoQ Qgp.
Import QfR QdL Qas Qew Qah QdI Qac Qae.
Import panProps.

 
Theorem YkEz {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet bytes(wide X:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes /\Yau u in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
YbH bs tx log bo arr floor ->
mapped s ->G s ->YeO dir(w2n arr+128)(w2n tx)X s ->
Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
(forall q,List.In q items ->Yat X q) ->
YEU s tx prior log kb address(w2n tx)items hp outer registry count ->
Ya s(strlit "key")kb ->
eval s YCp<>Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B & JB & BA & AT & AF)M((Wide & Cat) & Links)Read
(pr & (rn & _ & _ & _ & _ & _ & Owners & Ext & _) & _)Away
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)K Hit Run.
destruct Choice as[Bad|(r & I & W & Pair)];[contradiction|].
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Wide as(top & old & fresh & warm & Full).
change(YFq s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P & _ & _ & BT & TF & FM & MF & FH & Bs & Ts & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
assert(Lay:Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_ & Ah & L & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & (Gr & Sep) & ND & Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A & C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof(QfR.Yd8 s bs tx msg fence first X wide Wide Incl)as RX.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(Yb81 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>YR bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YQX r items).
assert(Group:YcS s hp owns(r::(rest++active))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(Yrl _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yv r<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & Align & Grow & HitId & _ & _ & Gt & Keep & Peers).
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold Yo in H0;rewrite H in H0;injection H0 as <-.
assert(Cells:forall a,YhQ bs tx msg active a ->memory t a=memory s a).
{ intros a[C|[C|[C|(q0 & b & len & InQ & Sg & C)]]].
- apply(Keep bs 80 a);[left;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[left;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[left;right;auto|right;lia|unfold YA in *;lia].
- exact(Peers q0 b len a(List.in_or_app _ _ _(or_intror InQ))Sg C). }
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[A|[T|[MsgCell|(i & b & n0 & Ii & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply List.in_or_app;now left|auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yao(strlit "bs")Ydm _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yao(strlit "ts")YcEn _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
split.
- split.
+ exact(Yb16 s bs tx msg fence first hp old fresh warm wide Full t stop Pt Align Grow BG TG Dom Byte Cells).
+ refine(YbrU s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm
(w2n tx)parts records zones ix M Cat Full Cold Pt(proj1 Grow)_ _ Dom Byte Frozen _).
* refine(Yao(strlit "bal_accounts")YgW _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
* intros b len Pick a C;destruct(Areas b len Pick)as(O & Lo & _);refine(Keep b len a(or_intror O)_ C);right;lia.
- exact(Ya7e s t bs tx msg fence first hp stop old fresh warm wide Full Cold Pt(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QdIG.

Module QdIH.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Open Scope N_scope.

Import QEb Qa4c Qe0 Qa4 Qaq Qad.
Lemma YjCB {F}(s:state 64 F)tx fresh address tab off:
List.Forall2(YaP s tx)tx_rows fresh ->
List.NoDup(map Yv fresh) ->
Yj s tx 32=Word address ->List.In off[8;24;40;56] ->Yj s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a /\record_offset a=off /\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists 0%nat,(Build_record_table 8 20 24 32)
|exists 2%nat,(Build_record_table 24 52 56 32)|exists 4%nat,(Build_record_table 40 52 56 8)|exists 6%nat,(Build_record_table 56 20 24 8)];
repeat split;discriminate. }
destruct Row as(i & a & A & <- & Diff).
destruct(YCD _ _ _ i a Tr A)as(u & U & (_ & Su) & _).
destruct(YCD _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(v & V & (_ & Sv) & _).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Lemma YllT {F}(s:state 64 F)tx old fresh warm address:
List.Forall2(YaP s tx)tx_rows fresh ->
List.NoDup(map Yv((old++fresh)++warm)) ->
Yj s tx 32=Word address ->
(forall r,List.In r old ->Yv r<>address) /\
(forall i,List.In i[8;24;40;56] ->Yj s tx i<>Word address).
Proof.
intros Tr Unique Slot.
rewrite List.map_app in Unique;apply YNg in Unique as(U & _).
split.
- intros r I;destruct(Ybg s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))
as(pre & item & post & Eq & (_ & V) & _).
cbn[record_offset]in V;rewrite Slot in V;injection V as ->.
exact(Qa4c.nodup_app_apart Yv old fresh r item U I ltac:(rewrite Eq;apply List.in_elt)).
- intros i I V;rewrite List.map_app in U;apply YNg in U as(_ & N).
exact(YjCB s tx fresh address address i Tr N Slot I V eq_refl).
Qed.

Lemma YkSj {F}(t:state 64 F)(hp top:word 64)r q:
Ybb t top q ->Yv q=Yv r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
forall b len,YV q b len ->YV r b len \/w2n hp<=w2n b.
Proof.
intros(_ & _ & _ & Live)Id[->|Low]b len Seg;[now left|].
destruct Live as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
destruct Lay as((F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
End QdIH.

Module Qc7T.
Import QJB.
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
Import QuA Qa9F Qar.
Import ListNotations.

Definition Yatc(row q:table_instance):=
if decide(Yv q=Yv row)then row else q.

Lemma YdRz(row:table_instance)xs:
(forall q,List.In q xs ->Yv q=Yv row ->
Yas q=Yas row /\table_stride q=table_stride row) ->
List.Forall2 Ybyr xs(List.map(Yatc row)xs).
Proof.
induction xs as[|q xs IH];intros Sizes;cbn;constructor.
- unfold Ybyr,Yatc;destruct(decide _)as[E|E];[exact(conj E(Sizes q(or_introl eq_refl)E))|auto].
- exact(IH(fun r I=>Sizes r(or_intror I))).
Qed.

Lemma YdRB row xs q:
List.In q(List.map(Yatc row)xs) ->
(q=row /\exists r,List.In r xs /\Yv r=Yv row) \/
(List.In q xs /\Yv q<>Yv row).
Proof.
intros M;apply List.in_map_iff in M as(r & <- & I);unfold Yatc.
destruct(decide _)as[E|E];[left;split;[reflexivity|exists r;auto]|right;auto].
Qed.

Lemma YkHa {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns row:
YFq s bs tx msg fence first hp old fresh warm owns ->
forall(t:state 64 F)stop,Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a ->memory t a=memory s a) ->
(forall q,List.In q((old++fresh)++warm) ->Yv q=Yv row ->
Yas q=Yas row /\table_stride q=table_stride row) ->
YcS t stop owns(row::YQX row((old++fresh)++warm)) ->
YFq t bs tx msg fence first stop
(List.map(Yatc row)old)(List.map(Yatc row)fresh)(List.map(Yatc row)warm)owns.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep Sizes Group.
pose proof(YdRz row old(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as O.
pose proof(YdRz row fresh(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))as T.
pose proof(YdRz row warm(fun q I=>Sizes q(in_or_app _ _ _(or_intror I))))as W.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- refine(Y81 t bs _ _ _ _ O). apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ refine(Y81 t tx _ _ _ _ T). apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(Y81 t msg _ _ _ _ W). apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros spec[<-|[<-|[]]];vm_compute;discriminate.
* split.
-- refine(Ywe t stop owns _ _ _ Group).
intros q I;rewrite <-!List.map_app in I.
destruct(YdRB _ _ _ I)as[(-> & _)|M];[now left|right;now apply Yrl].
-- split;[|intros b len P;specialize(Bounds b len P);lia].
rewrite <-!List.map_app,<-(YkXT _ _(YdRz row _ Sizes));exact Unique.
Qed.
End Qc7T.

Module QdII.
Import QzI.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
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

Import Qbf Qa9 Qbb Qbm Qcq QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QhX.
Import QakC QdL QOr QanY QiI QdJ QcV.
Import QdU.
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
Import Qc4 QaA QfR QTB QbM Qas QiI QgC QT Qa2 QU QdJ QzN QuV QhX Qr3 Qj8 QQ QuG QakT Qac QaXc QbN6 QbSK QME QcU Qjo Qmy Qi8 QaR QN Qaq Qar Qad Qa4.
Import Qd2 QlH QF9.
Import Qbx QdU Qalx QlT QaG QjS QdI Qaz Qae.
Import Qkh QaD.
Import QbW Qcb QjG QZs.

Import Qgp QmO Qjj.
Open Scope N_scope.
 
Import QdIH Qc7T Qamr Qbwm Qayq QJB Qa4.
Theorem YkDU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix row:
mapped s ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YFq t bs tx msg fence first top
(List.map(Yatc row)old)(List.map(Yatc row)fresh)(List.map(Yatc row)warm)owns ->
Yj s tx 32=Word(Yv row) ->
(forall r,List.In r(old++fresh) ->Yv r=Yv row ->
row=r \/w2n hp<=w2n(array_keys(table_arrays_at row))) ->
(forall a,YA tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->Yv r<>Yv row ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->memaddrs t=memaddrs s ->be t=be s ->

YpX s dir ceiling more others zs ix ->
(forall b len,Yea s hp dir more others zs b len \/YV ix b len ->
forall a,YA b len a ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)Sub Post Slot32 Moves Cells RowWords Stop Grow Accounts Key Dom Byte(m & Alt & AltLimit & Id & Live)Keep.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->Ybb s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
destruct(YllT s tx old fresh warm(Yv row)Tx ND Slot32)as(NoBlock & NoMark).
pose proof Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & PostGroup & _).
set(new:=List.map(Yatc row)old++List.map(Yatc row)fresh).
assert(ReadyNew:forall q,List.In q new ->Ybb t top q).
{ intros q I;exact(proj1(proj1 PostGroup q(in_or_app _ _ _(or_introl I)))). }
assert(Pick:forall q,List.In q new ->exists r,List.In r(old++fresh) /\Yv q=Yv r /\
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))).
{ intros q I;unfold new in I;rewrite <-List.map_app in I.
destruct(YdRB _ _ _ I)as[(-> & r & Ir & IdR)|(Iq & _)].
- exists r;exact(conj Ir(conj(eq_sym IdR)(Moves r Ir IdR))).
- exists q;auto. }
pose proof(proj1 Alt)as A;unfold Yo in A;rewrite Ptr in A;injection A as <-.
assert(ix=index).
{ refine(Ya6 s hp hp ix index(YaO _ _ _ Live)
(YaO _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(YcTw parts records others zones)as Shrink.
set(common:=fun v=>records v /\others v).
pose proof(Ya4X s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,Yea s hp dir parts common zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(YvN s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
set(ext:=Yvu parts hp top).
assert(Shape:ext=parts \/ (ext=YoK parts hp top /\w2n hp+24<=w2n top)).
{ unfold ext,Yvu;destruct(decide _);auto. }
pose proof(YoN s t hp top dir parts ext common zones Both M Dom Byte Stop Grow Shape Accounts Pieces)as Dt.
assert(Extend:forall b len,Ycr parts records zones b len ->Ycr ext common zones b len).
{ intros b len P;destruct(Shrink b len P)as((p & size & Cover & L & R) & Separated).
split;[exists p,size;split;[unfold ext,Yvu;destruct(decide _);[left|];exact Cover|lia]|exact Separated]. }
exists top,ext,common,zones,(List.map(Yatc row)old),(List.map(Yatc row)fresh),index.
do 4(split;[assumption|]).
split.
- refine(YaBp t top _ owns _(fun b len P=>Sub b len(or_introl P))_).
refine(Ywe t top owns _ _ _ PostGroup);intros;apply in_or_app;now left.
- split.
+ intros q I Case.
assert(Pre:List.In q(old++fresh) /\Yv q<>Yv row /\
(List.In q old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv q))).
{ destruct Case as[Old|(i & Off & Slot)].
- destruct(YdRB _ _ _ Old)as[(_ & r & Ir & Eq)|(O & Diff)].
+ contradiction(NoBlock r Ir Eq).
+ split;[apply in_or_app;now left|auto].
- assert(SlotS:Yj s tx i=Word(Yv q)).
{ unfold Yj in *;rewrite <-Slot;symmetry;apply Cells.
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite <-List.map_app in I.
destruct(YdRB _ _ _ I)as[(-> & _)|(O & Diff)].
+ contradiction(NoMark i Off SlotS).
+ split;[exact O|split;[exact Diff|right;exists i;auto]]. }
destruct Pre as(Iq & Diff & StrongQ).
exact(Yanz s t hp top q(Strong q Iq StrongQ)Grow Dom Byte(fun b len a S=>RowWords q Iq Diff b len a S)).
+ split.
* intros q I;destruct(Pick q I)as(r & Ir & Eq & Move).
exact(Ydmc s t hp top dir parts common zones r q Both
(fun b len P=>Shrink b len(Sep r Ir b len P)) (ReadyNew q I)Eq Move).
* split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(Yanz s t hp top index Ready Grow Dom Byte(fun b len a S=>Keep b len(or_intror S)a)).
-- split.
++ intros b len c k[Prefix|[Record|(q & I & Seg)]]Sg.
** exact(Apart b len c k(or_introl Prefix)Sg).
** exact(Apart b len c k(or_intror(or_introl Record))Sg).
** destruct(Pick q I)as(r & Ir & Eq & Move).
destruct(YkSj t hp top r q(ReadyNew q I)Eq Move b len Seg)as[Old|Above].
--- apply(Apart b len c k);[right;right;exists r;auto|exact Sg].
--- right;pose proof(Yb71 s hp index Ready c k Sg);lia.
++ split;[exact Scratch|split].
** intros b len P;exact(Extend b len(Safe b len P)).
** split.
--- destruct Floor as(L & R & Z);split;[exact L|split].
+++ intros ad[AA _];exact(R ad AA).
+++ intros ad k b len[AA _];exact(Z ad k b len AA).
--- split;[exact(N.le_trans _ _ _ Bound Grow)|split].
+++ destruct Regions as(C & D & E & G & I).
exact(conj(Extend _ _ C)(conj(Extend _ _ D)(conj(Extend _ _ E)(conj(Extend _ _ G)(Extend _ _ I))))).
+++ exact(conj(Extend _ _ Registered)IndexAway).
Qed.
End QdII.

Module QdIJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QDl.
Import QV0 QwO.
Import QcgI Qbcj QbW.
Theorem YkDI {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
YyN s hp outer key ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall last row,Ybb t last row ->Yv row=Yv outer ->
row=outer \/table_stride row=table_stride outer /\w2n hp<=w2n(array_keys(table_arrays_at row)).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(YWF _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
intros last row Ready Id.
assert(R:YaM en next outer)by exact(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow)).
assert(Same:YaM fin next outer ->row=outer).
{ intros Same;exact(Ya6 t last next row outer Ready(proj1(YhL fin t next outer Frame Same))Id). }
assert(Move:forall ns ord ht,YaM fin ht(relocated_row outer next ns ord) ->
table_stride row=table_stride outer /\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros ns ord ht Live.
rewrite(Ya6 t last ht row _ Ready(proj1(YhL fin t ht _ Frame Live))Id).
split;[reflexivity|exact(proj1 Grow)]. }
destruct Query as[Query|(High & KeyFit)].
2:{ destruct(Yc2S en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[OldRow|(ns & ord & ht & Ht & _ & Moved)].
- left;exact(Same OldRow).
- right;exact(Move ns ord ht Moved). }
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct Q as[Z|Res].
- left;exact(Same(proj2(YaGV en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))).
- destruct(Y8U en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[OldRow|(ns & ord & ht & Ht & _ & Moved)].
+ left;exact(Same OldRow).
+ right;exact(Move ns ord ht Moved).
Qed.
End QdIJ.

Module QdIK.
Import Qa9 Qa4 Qcir.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QaB QbS2 Qctg QeH QT Qah QU Qba QaD QQ QaAO QaG QN Qaq Qar QCw QBY Qad Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qcir QY QT QU QaMR QcD QJl QZ QxD QaD QaI QQ QH4 QD5 Qac QaAO QNM QF6 Qbf QaG QN Qaq Qar QLc QBY Qad QeE Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.


Import Qbcj QbGH QdIJ.
Local Lemma YjIA {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YyN s hp target key ->
Ya s(strlit "t")(Yv target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
YaM t top row /\YcS t top owns(row::peers) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr[Q|[High End]]T K V Group Ne Bounds Log Run.
- exact(YdB4 s t hp log target key val ret owns peers M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run).
- exact(Yg2J s t hp log target key val ret owns peers M H Fit J Cap Tr High End T K V Group Ne Bounds Log Run).
Qed.

Local Lemma YjW6 {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YyN s hp target key ->
Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(Yo3,s)=(None,t) ->
exists top row src,Yo t top /\YaM t top row /\(row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
Yv src=hp /\Yas src=32 /\YaM t top src /\Yd5 t(Yv src) /\
Ya t(strlit "inner")(Yv src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
YcS t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yv src<>Yv q) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(YaCy mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YP _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:YcS en h owns(target::src::peers)).
{ eapply(Yki mid en h h owns _(Yaf5 mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
assert(Qe:YyN en h target key).
{ destruct Q as[Q|High];[left|now right]. destruct Q as[Z|(Allocated & Pre & Apart)].
- left;unfold Yd5,Yj;rewrite Old;[exact Z|].
pose proof(YAV s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->Yv target<>Yv q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YjIA en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re Qe Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Rel:row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ assert(Away:Yat(fun b n=>b=log /\n=YH)target).
{ intros b n c k[-> ->]Seg;exact(proj2(proj1 Group target(or_introl eq_refl))_ _ _ _ Log Seg). }
destruct(YkDI en fin h log target key hp rv Re He(proj2 Span)
ltac:(pose proof(w2n_lt hp);specialize(Bounds _ _ Log);lia)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)
Away Qe Me Tab Key Val Ev top row(proj1 Done)Id)as[Same|(Stride & High)];[now left|right;split;[exact Stride|lia]]. }
assert(Same:forall b len a,YV src b len ->YA b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yl t)a=memory(Yl mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yaj mid(Yv src)24(n2w 0))by(rewrite Addr;exact(YcsT s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YbqZ mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
split;[exact(YhL fin t top row Exit Done)|].
split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]]].
split;[exact(Yqf t h top src(Yed mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yd5,Yj;rewrite(Same(Yv src)88);[exact Empty|left;auto|].
unfold YA;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+ eapply(Yki fin t top top owns _(Yaf5 fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
* intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+ split.
* intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
* split.
-- intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YA in W;lia))).
-- intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq & Wq & Wide & Rep).
pose proof(Ycu s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YA in W;lia))).
Qed.

Theorem YkDP {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YyN s hp target key ->
Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->Ya s(strlit "key")valuekey ->
eval s YCp=Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists top row src,Yo t top /\YaM t top row /\(row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
Yv src=hp /\Yas src=32 /\YaM t top src /\
YcS t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yv src<>Yv q) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YjW6 s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & TrRow & Rel & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(Yd3W u t h log src valuekey ret owns(row::peers) (YP _ _ _ _ Sel M)Ptr(proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
assert(EndRow:YaM t top row).
{ destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
apply(Yqf t h top row);[apply(Yed u t h row TrRow D B)|lia].
intros b len a;exact(Rest' row b len a(or_introl eq_refl)). }
exists top,row,updated;split;[exact Pt|split;[exact EndRow|]]. split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QdIK.

Module QdIL.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY Qjc QZ QdL QbW QakC QN Qaq Qar QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma Yj8y {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns row:
YFq s bs tx msg fence first hp old fresh warm owns ->
YaM t top row ->
(forall r,List.In r(old++fresh) ->Yv r=Yv row ->Yas r=Yas row) ->
(forall a,YA bs 80 a \/YA tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->Yv r<>Yv row ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->
Yau s ->Yau t.
Proof.
intros(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)Done Width Cold Peer Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=YaC) ->
Yj s base(record_offset spec)=Word(Yv r) ->YaM s hp r ->
exists q,Yv q=Yv r /\Yas q=Yas r /\YaM t top q).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yv item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(Ya6 s hp hp item r Ready(proj1 Tr));congruence).
subst item;destruct(decide(Yv r=Yv row))as[Same|Diff].
- exists row;exact(conj(eq_sym Same)(conj(eq_sym(Width r I Same))Done)).
- exists r;split;[reflexivity|split;[reflexivity|]];apply(YpT t hp top r Grow);apply(Yed s t hp r Tr Dom Byte).
exact(Peer r I Diff). }
assert(Cells:forall spec,List.In spec tx_rows ->
Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Cold;right;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yhg s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as <-.
destruct(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)as(next & Id & _ & Ready).
exists top,next;split;[exact Stop|split;[now rewrite Id,Cells|exact Ready]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as <-.
destruct(Row bs YaC q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)as(next & Id & Size & Ready).
exists top,next;split;[exact Stop|split].
+ rewrite Id.
destruct Sb as(D & Val);split;[now rewrite Dom|unfold Yj;rewrite Cold;[exact Val|]].
left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj Ready(eq_trans Size Wb)).
Qed.
End QdIL.

Module QdIM.
Import Qba Qcky.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA Qbnm Qbcj QbKi Qa9F QbaY QaOG QU QJB QLb Qp7 QaD QaWM QQ QbW QaG QaR QN Qaq Qar QCw Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Import QbM QdJ.
Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QoQ Qgp.
Import QfR QdL Qas Qew Qah QdI Qac Qae.
Import panProps.

Import QdII QdIK QdIL Qc7T Qa4 QY.
Theorem YkEA {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet bytes(wide X:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes /\Yau u in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
YbH bs tx log bo arr floor ->
mapped s ->G s ->YeO dir(w2n arr+128)(w2n tx)X s ->
Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
YEU s tx prior log kb address(w2n tx)items hp outer registry count ->
Ya s(strlit "key")kb ->
Ya s(strlit "addr")target ->Ya s(strlit "outer")address ->
(w2n target<=w2n log \/YyN s hp outer target) ->
eval s YCp=Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B & JB & BA & AT & AF)M((Wide & Cat) & Links)Read
(pr & (rn & _ & _ & _ & _ & _ & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)K Addr Table Query Miss Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Wide as(top & old & fresh & warm & Full).
change(YFq s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P & _ & _ & BT & TF & FM & MF & FH & Bs & Ts & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
assert(Lay:Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_ & Ah & L & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & (Gr & Sep) & ND & Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A & C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
set(active:=(old++fresh)++warm)in *.
destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:YyN s hp outer target).
{ destruct Query as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YQX outer active).
assert(Group:YcS s hp wide(outer::rest)).
{ refine(Ywe s hp wide active _ _ Gr).
intros q[<-|I0];[exact InO|exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->Yv outer<>Yv q)
by(intros q I;exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I)))).
assert(Log:wide log YH)by(apply Sub;left;left;right;right;right;left;right;split;reflexivity).
destruct(YkDP s t hp log outer target kb ret wide rest
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Done & Rel & Align & Grow & Eq & Size & New & _ & _ & Gt & Unique & Keep & Peers).
assert(Sizes:forall q,List.In q active ->Yv q=Yv row ->
Yas q=Yas row /\table_stride q=table_stride row).
{ intros q I E;rewrite(Ya6 s hp hp q outer(proj1(proj1 Gr q I))(proj1 Ro)(eq_trans E Eq)).
split;[exact(eq_sym Size)|destruct Rel as[->|[Stride _]];congruence]. }
assert(Moves:forall q,List.In q(old++fresh) ->Yv q=Yv row ->
row=q \/w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros q I E;rewrite(Ya6 s hp hp q outer(proj1(proj1 Gr q(List.in_or_app _ _ _(or_introl I))))(proj1 Ro)(eq_trans E Eq)).
destruct Rel as[R|[_ R]];auto. }
assert(Cells:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a ->memory t a=memory s a).
{ intros a[C|[C|C]].
- apply(Keep bs 80 a);[apply Sub;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[apply Sub;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[apply Sub;right;auto|right;lia|unfold YA in *;lia]. }
assert(Other:forall r,List.In r(old++fresh) ->Yv r<>Yv row ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I Ne b len a;apply Peers with(q:=r);unfold rest;apply Yrl;split;[apply List.in_or_app;now left|congruence]. }
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold Yo in H0;rewrite H in H0;injection H0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yao(strlit "bs")Ydm _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yao(strlit "ts")YcEn _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(Span:w2n hp<=w2n stop<=w2n Yy)by lia.
assert(After:YcS t stop wide(row::YQX row active)).
{ refine(Ywe t stop wide _ _ _ Gt).
intros q[<-|I];[right;now left|right;right].
apply Yrl in I as(A & D);apply Yrl;split;[exact A|congruence]. }
pose proof(YkHa s bs tx msg fence first hp old fresh warm wide row Full t stop Pt Align Span BG TG Dom Byte Cells Sizes After)as Post.
split.
- split.
+ exists stop,(List.map(Yatc row)old),(List.map(Yatc row)fresh),(List.map(Yatc row)warm);exact Post.
+ refine(YkDU s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm
(w2n tx)parts records zones ix row M Cat Full Sub Post _ Moves(fun a C=>Cells a(or_intror(or_introl C)))Other Pt(proj1 Span)
_ _ Dom Byte Frozen _).
* rewrite Eq;exact(proj2 Slot).
* refine(Yao(strlit "bal_accounts")YgW _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yqn,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
* intros b len Pick a C;destruct(Areas b len Pick)as(O & Lo & _);refine(Keep b len a(Incl b len O)_ C);right;lia.
- refine(Yj8y s t bs tx msg fence first hp stop old fresh warm wide row Full Done _ _ Other Pt(proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
+ intros q I E;exact(proj1(Sizes q(List.in_or_app _ _ _(or_introl I))E)).
+ intros a[C|C];apply Cells;auto.
Qed.
End QdIM.

Module QdIN.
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
Import QhC QbzE Qb9 Qb4i QY QU Qp7 QaD QQ QbW QbTS QaR Qaq Qar QaDn QaO Qbm QaT Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Import QdIG QdIM Qbcj QaCS QmO QcU QcC Qas QaA QdI QCw QfR.
Theorem YkEE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address items target ret X
cell dir floor packet(stop:word 64)(wide:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yau u in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
YbH bs tx log bo arr floor ->
G s ->YeO dir(w2n arr+128)(w2n tx)X s ->
mapped s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Yb4 s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(Yawd,s)=(Some(panSem.Return ret),t) ->
(forall q,List.In q items ->Yat X q) ->G t.
Proof.
intros builder G Sub Incl Bounds Gs Read M R B A Addr Key Table Pos Run Away.
pose proof(Yd8 s bs tx msg fence first X wide(proj1(proj1 Gs))Incl)as RX.
destruct(Ybjr s t bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s en Entry Gs)as Ge.
pose proof(Ym8 _ _ _ _ s en Entry Read)as Ce.
refine(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide fin t Exit _).
destruct(classic(eval en YCp=Some(ValWord(n2w 1))))as[Miss|Hit].
2:{ exact(YkEz en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Away Selected K Hit Update). }
refine(YkEA en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Selected K Ad T _ Miss Update).
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YbpU en bs tx msg fence first hp outer target
(Yb2 s en bs tx msg fence first target
(Ya1 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya1 s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:Yas outer=20).
{ destruct(Ybg _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yv outer=Yv q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yv q))in Sq;congruence).
rewrite(Ya6 en hp top outer q(proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End QdIN.

Module Qb5c.
Import QaC7 QaSB Qcf.
Import QdIE QdIF QdIN QaCS Qu5 QdZ Qaz.
Import Qad.
Import QcC Qae QaG.
Import QaQL QaJp QmO Qbxz QdI QcU QaA QfR Qcm Qew Qah Qab QbM.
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
Import Qi7 Qavl QhC Qan5 Qb9 QaGe Qiw Qas QY QT Qan QaK Qap Qnl Qhk QQ Qsk Qn5 Qai Qao QJ Qcn QeR QaEK QaBJ Qiv Qw4 Qccu Qaa QaG QN Qa3 QG Qae.
Import Q2T QbgR.
Import Qcl6 QaD Qaq Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YkEJ input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n kb+128<=w2n log ->
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YBt x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
(forall a len,YR bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->
YbH bs tx log bo arr floor ->
Ygo start Yz sys ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->owns packet(w2n stop-w2n packet) ->
(forall b len,X b len ->owns b len) ->
G x ->R x ->
(YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z) /\
(forall rec,Ya0 x ev rec ->Ya0 z ev rec).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds(out & InitOut & Root)Nib Sp Pl Gap Space Packet Incl Rx Reads.
enough(Post:G z /\ (forall rec,Ya0 x ev rec ->Ya0 z ev rec)).
{ split;[|exact(proj2 Post)].
refine(YkEI input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
cell dir floor packet stop owns D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle Sub Bounds Rx Reads(proj1 Post)). }
destruct Track as(Input & Mode0).
destruct(YTt h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(YCr x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _) & _).
pose proof(YdD x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(YatI x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(Ya1 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Yb4 s bs tx msg fence first target)in Query.
assert(ModeKey:(Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qhk.YdQ s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(YfL s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT & item & address & inner & _ & _ & _ & _ & Rows & Sep).
assert(Away:forall q,List.In q inner ->Yat X q).
{ intros q I b n0 d size O;exact(Sep q I b n0 d size(or_introl O)). }
enough(RowsPost:G z /\ (forall child rec,YG child ->Ya0 s child rec ->YDZ s ->Ya0 z child rec)).
{ split;[exact(proj1 RowsPost)|].
intros rec Live.
exact(proj2 RowsPost ev rec Fr(YpM x s ev rec eq_refl Live)
(YaLf x args ls rt(YcV _ _ _ _(proj1 Map)At)En)). }
refine(YkE3 input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first first address inner target kb v X sys
cell dir floor packet stop owns D Sys(Yn _ _ _ _ _ _ Path Visit)U Pair Rows RT Away Room Low B L Addr Key ModeKey Run Time Query
(ex_intro _ out(conj InitOut(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path Visit))))
Nib Sp Pl Bounds Gap Space _(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x s eq_refl Rx)
(Ym8 _ _ _ _ x s eq_refl Reads)_).
- intros b len[A|(-> & ->)];[exact(Sub b len A)|exact Packet].
- intros en fin M Ge Ce Re Ad K Ox Pos Tail.
exact(YkEE en fin bs pl rows n bo arr tx log buf msg fence first first kb address inner target v X
cell dir floor packet stop owns Sub Incl Bounds Ge Ce M Re B L Ad K Ox Pos Tail Away).
Qed.
End Qb5c.

Module QdIO.
Import QaFS Qcag QbS5 Qcf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QPb QaYP QaPe Qiw QT Qah Qce Qap QbV QaV Qbr QBT Qqw QQ QbZ QeV Qab Qd7 Qag Qao QJ Qis Qaa QN Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YlhS {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
(forall x y,mapped x ->Yk5 x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YTW ->
lreach opcode h site x ->YJ site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
(forall site f args x body ls rt v z,List.In f YTW ->
lreach opcode h site x ->YJ site f args ->P x ->Ya0 x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya0 z ev rec) ->
P h ->Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t /\Ya0 t ev rec.
Proof.
intros M Ev Fr Move Write Stack Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE L))Ev). }
refine(YEG opcode h(fun u=>P u /\Ya0 u ev rec)YRd Yaet M _ _ _ YbQC r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px & Sx);split;[|exact(YhF x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px & Sx)Body Flow.
split;[|exact(YdYC h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(Ycbw h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px & Sx)En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold Yaet in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|exact(YhF x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ split;[|exact(Ydam x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(Y6K x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YbQD f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[|exact(Stack site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia))].
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End QdIO.

Module QdIP.
Import QaFS.
Import QdIO QaKG QPb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbS5 Qcag Qaqw QY QT Qt5 QZ Qap Qij QaV QQ Qbc Qcf Qao QJ QN Qa3 Qaz Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YlhT {F}(h t:state 64 F)ev rec r lower kb bs(P:state 64 F->Prop):
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
(forall x y,mapped x ->Yk5 x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YTW ->
lreach opcode h site x ->YJ site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,List.In f Yah2 ->
lreach opcode h site x ->YJ site f args ->P x ->Ya0 x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya0 z ev rec) ->
P h ->Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t /\Ya0 t ev rec.
Proof.
intros M Ev Fr Move Step Key Fit Room Sk Write Pre Init Run Good Time.
refine(YlhS h t ev rec P r lower M Ev Fr Move Step _ Pre Init Run Good Time).
intros site f args x body ls rt v z W L Here Ix Px En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52) \/ Ya0 z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(Ywn guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(YcV _ _ _ _(proj1 M)L)as C.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Ix Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(Ybzm x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QdIP.

Module Qb5d.
Import QdIP QaKG Qcf.
Import Qab.
Import QaG QaA Qcmc.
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
Import QayB Qa9B QvN QaJU Qatz QaBX QaFS QaCn QaGd QDP Qas QT Qce Qap QaD QaV QBT QQ Qa6 Qao QJ Qiv Qw4 QN Qa3 Qaz Qby Qae.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Import Qni QnF QbZg QccK QaCS QaJp QmO Qas QcU QcC QdI QbC Qad Qae Qac Qaq.

Import Qbn2 Qa6N Qub QPb.
Theorem YkEG(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
let I:=fun x=>YiP x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G x /\Read x in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->YbH bs tx log bo arr floor ->
w2n(YE bs)+64<=w2n arr+128 ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->YJ site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t /\
(forall rec,Ya0 h ev rec ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall site f args x body ls rt v z,List.In f Yah2 ->
lreach opcode h site x ->YJ site f args ->I x ->Ya0 x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya0 z ev rec) ->
Ya0 t ev rec).
Proof.
intros builder G Read I Sub Room Bounds AreaBound M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(YadO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YLf dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_ & Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->Yk5 x y ->I x ->I y).
{ intros x y Mx Op(Pre & Rx & C).
pose proof Op as(Gl & D & B & W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry & Cy).
exact(conj(YCr x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
enough(Step:forall site f args x body ls rt v z,List.In f YTW ->
lreach opcode h site x ->YJ site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z).
{ split;[exact(Yapj h t ev I r lower M Ev Fr Move Step Init Run Good Time)|].
intros rec Stack Fit RoomSk Keep.
exact(proj2(YlhT h t ev rec r lower kb bs I M Ev Fr Move Step Kb Fit RoomSk All Keep Init Stack Run Good Time)). }
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof Pre as(Bundle & Rx & ReadX).
destruct Bundle as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).

pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(YkR x ws bs item(proj1 Prefix)Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct Eff as[S|W].
{ refine(Move x z Mx _ Pre).
refine(conj Gl(conj D(conj B _))). intros a EndA;apply S;intro Bad;pose proof(Yuj ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia. }
split.
2:{ assert(Rz:Read z).
{ refine(YLf dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yo;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly & _);pose proof Bounds as(_ & JBound & ArrBound & _);destruct W as[W|W];apply W;right;lia. }
split;[|exact Rz].
destruct W as[Words|Block].
2:{ exact(YbNR x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _
Mx Gl D B Block(fun p len O=>Sub p len(or_introl O))AreaBound Bounds Rx). }
pose proof Bounds as(_ & JBound & ArrBound & TxBound & FloorBound).
assert(SafePrefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0 & os & fs & warm0 & H & Al & Max & BL & TL & MF0 & Fst & Limit & _).
split.
* refine(Yc45 x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) (w2n bs)
(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (proj1 Rx)SafePrefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YMx x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs)
(proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror SafePrefix)_(proj2 Rx)).
-- unfold Yo;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
}
destruct(Ybjk x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix Gl D B(or_intror W))as(_ & _ & _ & _ & Post).

split.
* refine(YJG x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ sel RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(Yaae x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb
K88 ltac:(lia)Before After Gl D B Early Rows).
++ exact(YDo x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner
(proj1 Order)Gap After Gl D B Block Rows).
Qed.
End Qb5d.

Module Qb5e.
Import Qas.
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
Import QaA Qf8 QayB Qb9 QaAD QaIr QaA7 Qaqw QaCK QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK Qap QaiY Qij QaV Qnf QD8 Qj9 Qsb QaTW QdN QQ Qa6 Qgr Qbc QeV Qat QXX Qv3 Qab QaC Qd7 Qao QJ Qac QcbY QbA Qh5 QaG QmP QaR QN Qaq Qar Qa3 QBl Qaz Qby QDy QaO Qad Qav Qae.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Import Qbn2 Qc7L QmO QaJp QbM.
Import QaCS Qcmc QcU QcC QdI QbC QnF Qub Qa6N QfR QFB QEK QaG Qac.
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
Import QjB Qas QT QsA Qt5 Qap Qij QaD QdN QQ Qa6 Qab Qao QJ QaKL Qiv Qw4 Qccs QN Qa3 Qaz Qby.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Import Qbxy.
Theorem YkEH(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
(sel owns:word 64->N->Prop)site args body ls rt v cell dir floor packet(stop:word 64):
let builder:=BuilderKeyBuffer buf in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,YR bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
G x ->Read x ->YiP z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G z /\Read z.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run G Read Sub Incl Early Bounds Rx ReadX.
split;[exact(proj1(YcCS h x z bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
sel site args body ls rt v M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run))|].
destruct(proj1(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x e eq_refl Rx)as Rc.
destruct(YgRn e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v cell dir floor packet _ owns sel
ltac:(lia)Mx Fr Name(All site x Lex) (Yh5 x e fl ev c d eq_refl Car)L
Order(Yd8 e bs tx msg fence first _ owns(proj1(proj1 Rc))Sub)Run Sub Early Bounds Incl
(conj(proj1 Rc)(conj(proj2 Rc)(Ym8 _ _ _ _ x e eq_refl ReadX))))as(R & LinksZ & ReadZ).
exact(conj(conj R LinksZ)ReadZ).
Qed.
End Qb5e.

Module QcMM.
Import QaBJ.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QYI QcH Q8L QaLN Qbzj Qbgh QcA Qah QSM Qau QaOF QaK Qaj QfE QdL QQ Qa6 Qab Qai QXN Qao QJ Qcn QavB QbTT Qcm Qaa Qbf QN Qaq Qar QG Qaz Qad.
Import QgK Qf3.
Import Qan QaBF Qp7 QaD Qj8 QbY2 Qck8 QaEK Qae.
Import QGw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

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
Import Qa90 QoQ Qgp.
Theorem YkEF input ctxt s0 fuel sys s t lower ws item bs pl rows n bo arr tx log buf msg fence first ret
cell dir floor packet bytes(owns sel:word 64->N->Prop)hp old fresh warm:
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start Yz sys ->reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
YaA s ws item ->YakV s ws ->
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
Yat(read_segments bs tx msg((old++fresh)++warm))item ->
YeO dir(w2n arr+128) (w2n tx)sel s ->Yf9 sel s ->(forall b len,sel b len ->24<=len) ->w2n bs<=w2n arr+128 ->
G s ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros builder G D start Sys At U P Work WS Live Reader Lay Sub Away Read ClearCache Sizes Early((_ & Cat) & Links)Run Time.
pose proof Live as(h & Ptr & _ & _ & Min & WC).
set(tables:=(old++fresh)++warm)in *.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & Gr & _).
assert(Group:YcS s hp(YR bs pl rows n bo arr tx log builder fence first)tables).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & Sep);split;[exact R|].
intros b len x size O Seg;exact(Sep b len x size(Sub b len O)Seg). }
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold Yo in H0,H;rewrite H in H0;injection H0 as <-.
set(X:=fun b len=>read_segments bs tx msg tables b len \/
(Yea s hp dir parts records zones b len \/YV ix b len)).
assert(Clear:Yat X item).
{ intros b len x size[R|R]Seg;[exact(Away b len x size R Seg)|].
exact(ClearCache ws item Live b len(proj1(Areas b len R))x size Seg). }
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(YafL input ctxt s0 fuel sys Yck s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|Selected];try solve[lia].
2:{ destruct(Areas b len Selected)as(Pick & Lo & Hi);specialize(Sizes b len Pick);lia. }
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(Ycu s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YF)with 2701132496 in Sponge;lia. }
destruct(Ydsn input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & AwayPost & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Yf4 s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Yck,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k YaEz ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.QaLN.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(Yck,s)(proj1 Ms)AtKey _ _ Run). }
destruct(Yhk Yck s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold Yo in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Frame:forall b len a,X b len ->YA b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YA in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
assert(Cells:forall a,YhQ bs tx msg tables a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r & b & len & I & Sg & C)]]].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C]. }
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;unfold YaEz;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;unfold YaEz;cbn;tauto).
split.
- split.
+ refine(Yb16 s bs tx msg fence first hp old fresh warm owns Lay t stop Top Al Span BG TG Dom Byte _).
exact Cells.
+ refine(YbrU s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp stop old fresh warm
(w2n tx)parts records zones ix Ms Cat Lay Cold Top(proj1 Span) (Names _ _) (Names _ _)Dom Byte Frozen _).
* unfold YaEz;cbn;tauto.
* unfold YaEz;cbn;tauto.
* intros b len Pick a C;exact(Frame b len a(or_intror Pick)C).
- exact(Ya7e s t bs tx msg fence first hp stop old fresh warm owns Lay Cold Top(proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QcMM.

Module QcMN.
Import QaV Qao.
Import List.
Import Qae.
Import QbC QhX.
Import ListNotations.
Import Qaq QJ Qbr Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT QcT Qbb QT QU QafO Qc5 QQ Qab Qdp Qd7 QUl QaNm QN QaO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Parameters.
Import QaA QaUw Qa5t Qa9y Qa9x Qas QY QZ Qa9 QccM QcU QaG QaR Qar Qad Qbm QaT Qcd QcC QeE QbW QTB.

Import QlY Q84 QaCS.

Theorem YkEy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop key result(owns:word 64->N->Prop):
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped s ->Ygi s bs key ->
Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
G s ->G t.
Proof.
intros G Sub M Ready K Run Init.
pose proof(proj1(proj1 Init))as Tables.
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(YcxC s bs key hp H A Ready)as(tab & Slot & Target).
destruct(Yoj s t bs tab result(proj1 M)Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YhL s en h r Entry Row)Q)). }

destruct(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s en Entry Init)as(Live & Links).
apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin t Exit).
split.
- exact(proj1(YbNS en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop tab key(n2w 1)ret owns
Sub Me Live(or_introl SlotE) (YaaE en owns tab key TargetE)T Key V Body)).
- assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
exact(YaCZ en fin bs tx msg fence first owns true YaC
tab key(n2w 1)ret(proj1 Live)B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)
SlotE Me T Key V(or_introl TargetE)Body).
Qed.
End QcMN.

Module Qc7U.
Import QaJp QmO QbM Qa2 QhJ QvN Qh0.
Import QfR.
Import QaO QbnW QdM QTD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qf8 Qamw QJf QjB Qh0 QaZ7 QvN Q84 QaGd QahW Quw QaQ8 QT QzQ QU Qbd Qdl FirstDirectRows Qt5 Qp7 Qij QaD QQ Qa6 Qbc Qac QbKI QbKJ QN Qaq Qa3 Qaz Qby QDy QaxV Qad Qav.
Import Qb9 Qh5 QayB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.

Import Qbn2 QcMJ QaCS QdI QcU QcC.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.


Theorem YkEC(c t:state 64 F)addr v:
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n(YE bs)+64<=w2n arr+128 ->G c ->
evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Ya mid(strlit "addr")addr /\G mid /\(Ygi c bs addr ->Ygi mid bs addr) /\
(forall w item kb sel,
88<=w2n w ->YbB c w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yb7 c w bs ->YeO dir(w2n arr+128) (w2n tx)sel c ->
(forall b len,sel b len ->owns b len) ->
YbB mid w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Yb7 mid w bs /\YeO dir(w2n arr+128) (w2n tx)sel mid).
Proof.
intros M Addr Sk Order Early Inv Run.
assert(Sub:forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
pose proof(proj1 M)as C.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
- pose proof(YbNR c x1 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Bounds Inv)as Iu.
assert(Mu:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(K:Ya x1(strlit "k")(YE bs))by apply YaS.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg x1 tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP x1 mid 24 "k" tx(Yv q) (YE bs) (proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x1 en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yv q)).
{ change(Yj(Yl en)tx 24=Word(Yv q));rewrite Entry;exact(proj2 Slot). }

pose proof(Yd2C bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YeOs en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yv q) (YE bs) (n2w 1)r owns spec
Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done & _).
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as EndReg.
split;[exact EndReg|].
set(builder:=BuilderKeyBuffer buf).
assert(Rc0:Yak c bs pl rows n bo arr tx log builder msg fence first)
by exact(Yd8 c bs tx msg fence first _ owns(proj1(proj1 Inv))Sub).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
split.
{ intro Original.
pose proof(Yaz0 c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yhx c c1 bs addr eq_refl Original))as Kz.
exact(YaSj x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(Yhx z1 x1 bs addr eq_refl Kz)Mu K Mark). }
intros w item kb sel Low Cache Placed Read Inc.
pose proof(proj1 Iu)as(Tables & _).
pose proof Tables as(hp & os0 & fs0 & wa0 & H & Al & Lim & _ & _ & _ & _ & _ & Bsg & Tsg & _).
destruct(proj2 Iu bs tx Bsg Tsg)as(_ & Fields & _).
destruct(YbJn x1 mid bs tx msg fence first owns
ltac:(apply Sub;left;left;left;auto)ltac:(apply Sub;left;right;auto)ltac:(apply Sub;right;auto)
Mu Tables ltac:(apply Sub;left;apply active_key_region)
(Fields(Build_record_table 24 52 56 32)ltac:(cbn;tauto))Order K Mark)as(_ & Hold & Preserve).
split;[exact(Preserve w item kb pl rows n bo arr log builder
(Y0N c x1 w item kb bs pl rows n bo arr tx log builder msg fence first Cache Order G1 D1 B1 U1))|].
split.
+ refine(YgX c mid w bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros a LowA HighA;transitivity(memory x1 a).
* apply(Hold(n2w 88)(w2n bs+80-88));[apply Sub;left;left;do 5 right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
* apply U1;left;destruct Order;lia.
+ destruct(Y9X(YdR 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mu H Al Lim Mark Logic.I)as(top & Ptr & _ & Grow & _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Byte & _).
assert(Gx:globals x1=globals c)by exact G1.
refine(YLf dir tx(w2n arr+128)sel c mid M Read _(eq_trans Dom D1) (eq_trans Byte B1)_ _ _).
* intros h1 E;unfold Yo in E,H;rewrite Gx,E in H;injection H as <-;exists top;auto.
* transitivity(FLOOKUP(globals x1)(strlit "bal_accounts"));[|now rewrite Gx].
exact(YbD _ _(@Yms F(strlit "bal_accounts")) (YdR 24 "k")
ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
* transitivity(FLOOKUP(globals x1)(Yae false));[|now rewrite Gx].
exact(YbD _ _(@Yms F(Yae false)) (YdR 24 "k")
ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
* intros b0 len O Lo _ a Cell;rewrite(Hold b0 len a(Inc b0 len O)Cell).
apply U1;right;unfold YA in Cell;lia.
Qed.
End Lookup.
End Qc7U.

Module Qc7V.
Import QbC.
Import QbgQ QdM QfY.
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
Import QJf QjB Qh0 QvN Qa24 Q4W Q84 QbeH QbeG QCE QahW Qa4i QT QU Qp7 QaK Qaj QaD QQ Qa6 Qab Qai QXN Qaf QJ QaW Qcn Qac QgK Qcb1 Qcb2 QcwD Qo7 Qcm QaG QN Qaq Qar QG Qad.
Import Qb9 Qh5 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaBJ.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QYI QcH Q8L QaLN Qbzj Qbgh QcA Qah QSM Qau QaOF QaK Qaj QfE QdL QQ Qa6 Qab Qai QXN Qao QJ Qcn QavB QbTT Qcm Qaa Qbf QN Qaq Qar QG Qaz Qad.
Import QgK Qf3.
Import Qan QaBF Qp7 QaD Qj8 QbY2 Qck8 QaEK Qae.
Import QGw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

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
Import Qa90 QoQ Qgp.
Import QcMM QcMN QaJp QaCS QmF Qa2 QhJ QaxV Qas.
Theorem YgQ2 body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(body=Yh guestFn_get_storage_original \/body=YAo) ->
reached QG.entry_call start Yz sys ->reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yb7 c ws bs ->
YsB bs tx msg item ->Yah bs tx ->Ygi c bs addr ->Ya c(strlit "addr")addr ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
YeO dir(w2n arr+128) (w2n tx)sel c ->Yf9 sel c ->
(forall b len,sel b len ->owns b len) ->w2n bs<=w2n arr+128 ->
G c ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->G t.
Proof.
intros builder G D start Choice Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Early Init Run Cut.
assert(Frame:forall u z,Yl z=Yl u ->G u ->G z)
by(intros u z;apply(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,
reached Yz sys(Yh guestFn_record_pre_state_read)en /\Yl en=Yl c /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin /\Ya before(strlit "addr")addr /\
reached Yz sys Yck before /\evaluate(Yck,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YYe _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yaey _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & _ & Path & Read & Exit)].
- exact(Frame c t E Init).
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yhx c mark bs addr Entry Key)as Rk.
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(YdJr c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo & hi & Minimum & Bound & Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaN _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Ydsv input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
pose proof(Frame c mark Entry Init)as Rm.
pose proof(Frame marked before Next
(YkEy mark marked bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr val owns Sub Mm Rk A Write Rm))as Rb.
assert(Cov:YeO dir(w2n arr+128)(w2n tx)sel marked).
{ pose proof(proj1(proj1 Rm))as(hp & os & fs & wa & H & Al & Lim & _).
destruct(Y9X(Yh guestFn_record_pre_state_read)mark marked hp(Some(panSem.Return val))ltac:(vm_compute;reflexivity)Mm H Al Lim Write Logic.I)as(top & Ptr & _ & Grow & _).
destruct(evaluate_invariants _ _ _ _ Write)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)sel mark marked Mm(Ym8 _ _ _ _ c mark Entry Cover)_ Dom Byte _ _ _).
- intros h E;unfold Yo in E,H;rewrite H in E;injection E as <-;exists top;auto.
- exact(YbD _ _(@Yms HostMemory.HostMemory(strlit "bal_accounts")) (Yh guestFn_record_pre_state_read)
ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- exact(YbD _ _(@Yms HostMemory.HostMemory(Yae false)) (Yh guestFn_record_pre_state_read)
ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- intros b len O _ _ a Cell.
exact(proj2(YcxK mark marked bs tx msg fence first addr val owns Mm Rk A Write(proj1(proj1 Rm))
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)ltac:(apply Sub;left;right;auto))b len a(Incl b len O)Cell). }
pose proof(proj1 Cache)as Live.
destruct Cb as(Lb & _ & _ & hq & old2 & fresh2 & warm2 & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl2 & Tr2 & Wa2 & G2 & _) & Sep).
pose proof(proj1(proj1 Rb))as(hp & old & fresh & warm & Lay).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BlT & TrT & WaT & GT & _ & Bounds).
assert(Eo:old2=old).
{ apply(Yg8 before hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yg8 before hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(Yg8 before hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.

apply(Frame done_ t Exit).
refine(YkEF input ctxt s0 k sys before done_ lower ws item bs pl rows n bo arr tx log buf msg fence first v
cell dir floor packet _ owns sel hp old fresh warm D Sys Path U P Work WS Lb Ready Lay(fun b len O=>Sub b len(or_introl O))_
(Ym8 _ _ _ _ marked before Next Cov)_(fun b len O=>proj1(proj2(Bounds b len(Incl b len O))))Early Rb Read Time).
+ intros b len d size I Seg.
destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & In & Part)]]].
* destruct(proj1(Loc d size Seg));destruct Order;unfold YS;lia.
* exact(proj1(proj2(Loc d size Seg))).
* exact(proj2(proj2(Loc d size Seg))).
* destruct(Sep r In d size b len(or_intror Seg)Part);[right|left];assumption.
+ intros w q L;destruct(live_cache_unique before ws item w q Lb L)as(-> & ->);exact(Clear ws item Live).
Qed.
End Qc7V.

Module QcMO.
Import QbC.
Import QbgQ QdM QfY.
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
Import QJf QjB Qh0 QvN Qa24 Q4W Q84 QbeH QbeG QCE QahW Qa4i QT QU Qp7 QaK Qaj QaD QQ Qa6 Qab Qai QXN Qaf QJ QaW Qcn Qac QgK Qcb1 Qcb2 QcwD Qo7 Qcm QaG QN Qaq Qar QG Qad.
Import Qb9 Qh5 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaBJ.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QYI QcH Q8L QaLN Qbzj Qbgh QcA Qah QSM Qau QaOF QaK Qaj QfE QdL QQ Qa6 Qab Qai QXN Qao QJ Qcn QavB QbTT Qcm Qaa Qbf QN Qaq Qar QG Qaz Qad.
Import QgK Qf3.
Import Qan QaBF Qp7 QaD Qj8 QbY2 Qck8 QaEK Qae.
Import QGw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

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
Import Qa90 QoQ Qgp.
Import QcMM QcMN QaJp QaCS QmF Qa2 QhJ QaxV Qas.
Import Qc7U Qc7V QdI Qa3 Qby.

Theorem YgQQ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->88<=w2n ws ->
reached QG.entry_call start Yz sys ->reached Yz sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yb7 c ws bs ->
YsB bs tx msg item ->Yah bs tx ->Ygi c bs addr ->Ya c(strlit "addr")addr ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
YeO dir(w2n arr+128) (w2n tx)sel c ->Yf9 sel c ->
(forall b len,sel b len ->owns b len) ->
G c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->G t.
Proof.
intros builder G D start Sk Early Bounds Room Low Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
destruct(YkEC bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns
Sub Room Bounds c t addr v Mc Addr Sk Order Early Init Run)as(mid & last & Path & Tail & Exit & Name & I & Keep & Carry).
destruct(Carry ws item kb sel Low Cache Placed Cover Incl)as(Cm & Pm & Rm).
apply(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last t Exit).
refine(YgQ2 YAo input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D(or_intror eq_refl)Sys(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Path))
U P Work WS Cm Pm Loc Order(Keep Key)Name Sub Rm _ Incl ltac:(destruct Order;lia)I Tail Cut).
intros w q L;destruct(live_cache_unique mid ws item w q(proj1 Cm)L)as(-> & ->).
exact(Clear ws item(proj1 Cache)).
Qed.
End QcMO.

Module Qb5f.
Import Qah Qew.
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
Import Q4W Q84 Qb9 QahW Quw QDP Qas QT QU Qp7 QaK QaD Qa6 Qai QJ Qcn Q2T QgK QbAr Qo7 QclS Qiv Qw4 QN Qaq Qar QG Qaz Qby Qad.
Import QbuM Qcl5 Qb4w QaBp QeX QjB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbC.
Import QbgQ QdM QfY.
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
Import QJf QjB Qh0 QvN Qa24 Q4W Q84 QbeH QbeG QCE QahW Qa4i QT QU Qp7 QaK Qaj QaD QQ Qa6 Qab Qai QXN Qaf QJ QaW Qcn Qac QgK Qcb1 Qcb2 QcwD Qo7 Qcm QaG QN Qaq Qar QG Qad.
Import Qb9 Qh5 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaBJ.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QYI QcH Q8L QaLN Qbzj Qbgh QcA Qah QSM Qau QaOF QaK Qaj QfE QdL QQ Qa6 Qab Qai QXN Qao QJ Qcn QavB QbTT Qcm Qaa Qbf QN Qaq Qar QG Qaz Qad.
Import QgK Qf3.
Import Qan QaBF Qp7 QaD Qj8 QbY2 Qck8 QaEK Qae.
Import QGw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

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
Import Qa90 QoQ Qgp.
Import QcMM QcMN QaJp QaCS QmF Qa2 QhJ QaxV Qas.
Import Qc7U Qc7V QdI Qa3 Qby.

Import QcMO QbD2.

Theorem YgRh body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v
cell dir floor packet stop(owns sel:word 64->N->Prop):
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
88<=w2n ws ->w2n ws<=w2n bs ->G c ->R c ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yah bs tx ->Ygi c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yh guestFn_get_storage_original \/
(body=Yfg /\w2n(YE bs)+64<=w2n log /\YfO c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->
YiP c bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\YqD c t /\
G t /\R t /\
forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->
YA base len watch ->memory t watch=memory c watch.
Proof.
intros G R Sub Incl Room Bounds Buffer Low WS Reg Reads D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
pose proof Bounds as(_ & JB & BA & _).
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
destruct(history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next & Move & Hold).
refine(conj Next(conj Move(conj _(conj _ Hold)))).
- destruct Init as(_ & item & address & inner & (Place & Cache) & Loc & _ & Clear & _).
assert(Safe:Yf9 sel c).
{ intros w q Lq;destruct(live_cache_unique c ws item w q(proj1 Cache)Lq)as(-> & ->);exact Clear. }
destruct Choice as[->|(-> & _ & _ & Sk)].
+ exact(YgQ2 _ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D(or_introl eq_refl)Sys At U P Work WS Cache Place Loc Order Key Addr Sub
Reads Safe Incl ltac:(lia)Reg Run Cut).
+ exact(YgQQ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D Sk Early Bounds Room Low Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl Reg Run Cut).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)sel c t Mc Reads _ Dom Byte _ _ _).
+ intros h H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Yhk body c t(w2n hp)v(proj1 Mc)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
+ refine(Yao(strlit "bal_accounts")YgW _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> & _)];vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> & _)];vm_compute;reflexivity.
+ intros b len O Lo _ a Cell;exact(Hold b len a O ltac:(lia)Cell).
Qed.
End Qb5f.

Module QccS.
Import Qv7.
Import QdH8 QdIu Qa5S Q0F.
Import Qcw1 Qcw2.
Import Qgx.
Import Qcmd Ql0 QaEM Qet QvZ QwI Qbp QcO.
Import QccR Qb9 Qh5 Qmk.
Import QjY QeD QGm Qas Qcj QlJ Qfq QeJ QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ QgK QoQ QbUf QbZp QbKW Qmz QGU Qi0 QB7 Qiv Qw4 QeX QaR QN Qaq QdY QG Qad.
Import Qb5b.
Import Qau.
Import QbUh QaSB.
Import QaRR QaKL QaKG Qcf.
Import Qb5c Qu5 QdZ.
Import Qcn.
Import QaV Qan5 Qj9.
Import Qb5d Qb5e Qb5f QaCS QmO QnF QcU QaA QdI QbC QfR QaG.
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
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby QaO QcC.
Import Q2T QbDX.
Import Q9H QbD2 QaQL QbHN QbD3 QbHO QoQ Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YeYR op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yab s ev ->Ycx bs tx msg fence first s ev ->(op=240 \/op=245) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
YrE s msg ->Yrv s bs tx msg fence first ->
Ybt s log ->Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
Yf9 chosen s ->YeO dir(w2n arr+128)(w2n tx)chosen s ->
w2n YF<=w2n bs ->
Ygo start Yz s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=Yh(Yaz op)in forall h z r,reached Yz s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->
G z /\Yce z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf9 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yd8 s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/YnT s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YcoU s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yy5 start s lower M(Qau.Yad _ _ _ D)U Pair Site ltac:(lia))as Arena.

set(d:=(op=?245)%N).
assert(Which:op=(if d then 245 else 240))by(unfold d;destruct Kind as[->| ->];reflexivity).
assert(Decl:opcode=Ye1 d)by(unfold opcode;rewrite Which;destruct d;reflexivity).
rewrite Decl in At,Body.
destruct(YkC0 input ctxt s0 k lower s t h z d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first
D U Pair Site Run Time(proj1 X)Fr Gap Buf Arena(proj1 Handles)Target(proj1(proj1 Gs)) (proj2 Gs)Rows Child(proj1 Journal)
At E Body Flow)as(Ctx & Sender & _).
destruct(Yicw tag O ws kb root stack tail l input ctxt s0 k lower s t h z ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet stop owns sel
D Work(proj1 Work)Before After Pin Buffer Journal U Pair Site At Run Time E Nest X Arena Buf
(conj Floor(conj Order Handles))Target C Ctx Body Flow Sender Under Nib Sp Pl Bounds Room Sub Incl
(conj Gh(Ym8 _ _ _ _ s h E Rs)))as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End QccS.

Module QbZw.
Import Qcw1 Qcw2.
Import Qgx.
Import Qcmd Ql0 QaEM Qet QvZ QwI Qbp QcO.
Import QccR Qb9 Qh5 Qmk.
Import QjY QeD QGm Qas Qcj QlJ Qfq QeJ QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ QgK QoQ QbUf QbZp QbKW Qmz QGU Qi0 QB7 Qiv Qw4 QeX QaR QN Qaq QdY QG Qad.
Import Qb5b.
Import Qau.
Import QbUh QaSB.
Import QaRR QaKL QaKG Qcf.
Import Qb5c Qu5 QdZ.
Import Qcn.
Import QaV Qan5 Qj9.
Import Qb5d Qb5e Qb5f QaCS QmO QnF QcU QaA QdI QbC QfR QaG.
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
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby QaO QcC.
Import Q2T QbDX.
Import Q9H QbD2 QaQL QbHN QbD3 QbHO QoQ Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YeYY op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yab s ev ->Ycx bs tx msg fence first s ev ->(op=241 \/op=242) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
YrE s msg ->Yrv s bs tx msg fence first ->
Ybt s log ->Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
Yf9 chosen s ->YeO dir(w2n arr+128)(w2n tx)chosen s ->
w2n YF<=w2n bs ->
Ygo start Yz s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=Yh(Yaz op)in forall h z r,reached Yz s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->
G z /\Yce z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf9 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yd8 s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/YnT s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YcoU s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yy5 start s lower M(Qau.Yad _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(YkDZ tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin
(conj Gh(Ym8 _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2 Target(proj1 Journal)
(fun b len H=>or_introl H)
(fun en mid=>YkDX tag input ctxt s0 k lower s en mid ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub U Pair(proj1 Work)Fr Gap Incl Room))as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End QbZw.

Module QccT.
Import Qgx.
Import Qcmd Ql0 QaEM Qet QvZ QwI Qbp QcO.
Import QccR Qb9 Qh5 Qmk.
Import QjY QeD QGm Qas Qcj QlJ Qfq QeJ QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ QgK QoQ QbUf QbZp QbKW Qmz QGU Qi0 QB7 Qiv Qw4 QeX QaR QN Qaq QdY QG Qad.
Import Qb5b.
Import Qau.
Import QbUh QaSB.
Import QaRR QaKL QaKG Qcf.
Import Qb5c Qu5 QdZ.
Import Qcn.
Import QaV Qan5 Qj9.
Import Qb5d Qb5e Qb5f QaCS QmO QnF QcU QaA QdI QbC QfR QaG.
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
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby QaO QcC.
Import Q2T QbDX.
Import Q9H QbD2 QaQL QbHN QbD3 QbHO QoQ Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YeY0 op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yab s ev ->(op=244 \/op=250) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
YrE s msg ->Yrv s bs tx msg fence first ->
Ybt s log ->Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
Yf9 chosen s ->YeO dir(w2n arr+128)(w2n tx)chosen s ->
w2n YF<=w2n bs ->
Ygo start Yz s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=Yh(Yaz op)in forall h z r,reached Yz s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->
G z /\Yce z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf9 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yd8 s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/YnT s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YcoU s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yy5 start s lower M(Qau.Yad _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(YkEb tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin
(conj Gh(Ym8 _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2)as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End QccT.

Module QccU.
Import QccR Qb9 Qh5 Qmk.
Import QjY QeD QGm Qas Qcj QlJ Qfq QeJ QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ QgK QoQ QbUf QbZp QbKW Qmz QGU Qi0 QB7 Qiv Qw4 QeX QaR QN Qaq QdY QG Qad.
Import Qb5b.
Import Qau.
Import QbUh QaSB.
Import QaRR QaKL QaKG Qcf.
Import Qb5c Qu5 QdZ.
Import Qcn.
Import QaV Qan5 Qj9.
Import Qb5d Qb5e Qb5f QaCS QmO QnF QcU QaA QdI QbC QfR QaG.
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
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby QaO QcC.
Import Q2T QbDX.
Import Q9H QbD2 QaQL QbHN QbD3 QbHO QoQ Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YeYS input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->Ycx bs tx msg fence first s ev ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
YrE s msg ->Yrv s bs tx msg fence first ->
Ybt s log ->Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
Yf9 chosen s ->YeO dir(w2n arr+128)(w2n tx)chosen s ->
w2n YF<=w2n bs ->
Ygo start Yz s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
forall h z r,reached Yz s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->
G z /\Ya0 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf9 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yd8 s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
assert(B:Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup L)Handles))). }
destruct(Links bs tx Bs Ts)as(Fields & Linked & _).
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj(proj2(proj2(proj1 Handles)))(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/YnT s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YcoU s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
set(wide:=fun p len=>owns p len \/O p len).
pose proof(YhY s bs tx msg fence first owns O(proj1(proj1 Gs))(proj1 Seed))as Wide.
assert(Sh:Inv h).
{ refine(YCr s h bs pl rows n bo arr tx log buf msg fence first ws kb O Before After _ Seed).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s h E
(conj(conj Wide(proj2(proj1 Gs)))Links))as WideH.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
destruct(YkDk input ctxt s0 k kb ws O cell dir floor packet stop wide s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Work Site U Pair Before After Ms Fetch B Target Order Floor Cut Init Journal Startup Under Nib Sp Pl Bounds ltac:(lia)Room
(fun p len H=>or_introl(Sub p len H))(fun p len H=>or_intror H)Log(proj1 Seed)
ltac:(intros p size Rel;right;exists ev,rec;split;[now left|exact Rel])
h z r At E Sh WideH(Ym8 _ _ _ _ s h E(YMX s dir(w2n arr+128) (w2n tx)sel O(fun p len H=>or_introl H)Rs))
(YhF s h ev rec(f_equal(@Yx _)E)Startup)Body Flow ltac:(lia))as(((T & Cat) & Names) & St).
exact(conj(conj(conj(Yd4 z bs tx msg fence first wide owns(fun p len H=>or_introl H)T)Cat)Names)St).
Qed.
End QccU.

Module QccV.
Import Qb5b.
Import Qau.
Import QbUh QaSB.
Import QaRR QaKL QaKG Qcf.
Import Qb5c Qu5 QdZ.
Import Qcn.
Import QaV Qan5 Qj9.
Import Qb5d Qb5e Qb5f QaCS QmO QnF QcU QaA QdI QbC QfR QaG.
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
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby QaO QcC.
Import Q2T QbDX.
Import Q9H QbD2 QaQL QbHN QbD3 QbHO QoQ Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YeY8 input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->Ycx bs tx msg fence first s ev ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
Yf9 chosen s ->YeO dir(w2n arr+128)(w2n tx)chosen s ->
w2n YF<=w2n bs ->
Ygo start Yz s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
forall h z r,reached Yz s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->
G z /\Ya0 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf9 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yd8 s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
pose proof X as(St & _).

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart)in Lim.

destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(Order & ws & item & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(Yi6C s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(YDW s u _(proj1 Ms)Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).

assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
set(Ix0:=fun u=>YiP u bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G u /\R u).
enough(Rules:
(forall site f args x body ls rt v y,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->YJ site f args ->Ix0 x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Ix0 y /\ (Ya0 x ev rec ->Ya0 y ev rec)) /\Ix0 h).
{ destruct Rules as(Writers & Entry).
destruct(YkEG h z ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns sel
Sub Room Bounds Early
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After
(fun site x Lex=>All site x(Yac _ _ _ _ Lex))
(fun site f args x body ls rt v y Choice Lex Here Pre En RunY EndY=>
proj1(Writers site f args x body ls rt v y Choice Lex Here Pre En RunY EndY))Entry Body Flow ltac:(lia))as(Post & Stack).
split;[exact(proj1(proj2 Post))|].
refine(Stack rec(YhF s h ev rec(f_equal(@Yx _)E) (proj1 St))ltac:(lia)ltac:(lia)_).
intros site f args x body ls rt v y Choice Lex Here Pre Live En RunY EndY.
assert(Case:f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct Choice as[<-|[<-|[<-|[<-|[]]]]];auto. }
exact(proj2(Writers site f args x body ls rt v y Case Lex Here Pre En RunY EndY)Live). }
split.
{ intros site f args x body ls rt v y Choice Lex Here(Pre & Rx & ReadX)En RunY EndY.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcD s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[|].
2:{ intro Live;destruct(proj1(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch)x site args Lex Here)
as(_ & _ & c & d & Tables).
exact(Ya0p x y bs pl rows n bo arr tx log builder msg fence first ev rec c d args body ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Fr Live Tables(All site x(Yac _ _ _ _ Lex))Order En RunY). }
exact(YkEH h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel owns site args body ls rt v cell dir floor packet stop Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY
(fun p len O=>Sub p len(or_introl O))Incl Early Bounds Rx ReadX).
- pose proof(Yu5 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yblz h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(Yhx s h bs addr E Read)Ch(YnS s h ws bs E Placed)PW Lex Here En)
as(-> & _ & Cx & Ready & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
refine(Yiwu input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec
D M(Yad _ _ _ D)Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia)Fr(YpM x c ev rec eq_refl Live)_ Cx Ready Arg RunY EndY).
destruct Cx as(_ & _ & _ & height & os & fs & wm & Rm & _).
exists height,os,fs,wm;exact Rm. }
assert(Take:YiP y bs pl rows n bo arr tx log buf msg fence first ws kb sel /\YqD c y /\
G y /\R y /\
forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->
YA base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(YgRh(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia)WS
(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(Ym8 _ _ _ _ x c eq_refl ReadX)D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_introl eq_refl)RunY _ _).
+ rewrite Run;exact Time.
+ exact(YCr x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yu5 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:YaLi s bs pl rows n bo arr tx log builder msg fence first Gd /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_ & ->).
pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _ & _ & _ & _ & J & _) & _).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:YfO h tx).
{ apply(proj2(Ygl s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
split;apply Marks;cbn;tauto. }
assert(Initial:Y4q h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_ & ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split.
+ exact(YcK s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E
(YCn s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+ intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YBt h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdD s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_ & prior & a & lo & inner & OK & Rows & _).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya1 h h bs tx msg fence first eq_refl)|].
destruct(YfS bs tx msg fence first s h ev E Target)
as(p & value & Pm & Cm & KeyAt & _).
rewrite Gas,Ptr in Pm;injection Pm as <-.
rewrite Gas,Cell in Cm;injection Cm as <-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:YlD bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(Ycz s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yqc s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(YaLh input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K
(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YBt x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(YbPP h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(YkEJ input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v cell dir floor packet stop owns
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After Track RunY EndY Pre(fun p len O=>Sub p len(or_introl O))Bounds Under Nib Sp Pl ltac:(lia)
Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Incl Rx ReadX)as(RegY & KeepStack).
exact(conj RegY(KeepStack rec)). }
destruct(Yckq input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(Yhx s h bs addr E Read)Ch(YnS s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)
as(-> & Arg & Rem & Ready).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
destruct Pre as(_ & it & address & inner & (_ & Cx) & _).
refine(YivL input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws it kb ev rec
D M(Yad _ _ _ D)Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia)Fr(YpM x c ev rec eq_refl Live)Arg
(All site x(Yac _ _ _ _ Lex))Order
(YcD x c ws it kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
Ready(proj2(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx))RunY EndY). }
assert(Take:YiP y bs pl rows n bo arr tx log buf msg fence first ws kb sel /\YqD c y /\
G y /\R y /\
forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->
YA base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(YgRh Yfg input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia)WS
(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(Ym8 _ _ _ _ x c eq_refl ReadX)D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YCr x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|exact(conj Gh(Ym8 _ _ _ _ s h E Rs))].
refine(YCr s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
End QccV.

Module QcMP.
Import Qag.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import panLang.
Import Qh9 Q4W QaIr QT Qa2 Qp7 Qap QaiY QaD QaV Qj9 Qsb QaTW QdN QQ Qa6 QeV Qab Qd7 Qao QJ QgK QcMe QbZh QcwC Qo7 QaS5 QN Qa3 QBl Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Import Qni QnF QbZg QccK QaCS QaJp QmO Qas QcU QcC QdI QbC Qad Qae Qac Qaq.

Theorem YkDL {F}(h t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cell dir floor packet stop(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=F)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->YbH bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->w2n(YE bs)+64<=w2n arr+128 ->
G h ->Read h ->
let P:=fun x=>YbgR x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YsB bs tx msg cache ->P h ->
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
P x ->G x ->Read x ->G z) ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->qbb h ev rec t /\G t.
Proof.
intros builder G Read Sub Room Bounds Incl Early Gh Rh P Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 F,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(YadO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YLf dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_ & Eq);apply W;lia. }
set(J:=fun x=>P x /\G x /\Read x \/G t).
 
set(I:=fun x:state 64 F=>forall z:state 64 F,Yx z=Yx x ->
memaddrs z=memaddrs x ->be z=be x ->J z).
assert(Close:forall x,mapped x ->J x ->I x).
{ intros x Mx[(Prior & Rx & C)|Result]z E D B;[left|now right].
destruct(Older x z Mx D B ltac:(intros;now rewrite(f_equal snd E:globals z=globals x))
ltac:(intros;now rewrite(f_equal fst E:memory z=memory x))Rx)as(Rz & Cz).
split;[|exact(conj Rz(Cz C))].
refine(Ycry x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x). }
assert(End:qbb h ev rec t /\I t).
2:{ destruct End as(Stack & End);destruct(End t eq_refl eq_refl eq_refl)as[(R & Result & _)|Result];exact(conj Stack Result). }
refine(Yca8 I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(Close h M(or_introl(conj Init(conj Gh Rh))))Q Run Good).
- intros x z E D B H u Eq Dom Byte;exact(H u(eq_trans Eq E)(eq_trans Dom D)(eq_trans Byte B)).
- intros site f args Stack Here x body ls rt r z At(Bank & Previous)En Body Flow.
split;[exact(YTY _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
apply(Close z(YP _ _ _ _ Body(path_mapped _ _ _ _ M At))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior & Rx & C)|Result];[left|now right].
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Older x z(path_mapped _ _ _ _ M At)Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))LowW Rx)as(Rz & Cz).
split;[|exact(conj Rz(Cz C))].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Ycry x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+ intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_ws f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow)Bank Previous Keys Words.
apply(Close z(YP _ _ _ _ Body(path_mapped _ _ _ _ M(Yac _ _ _ _ At)))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior & Rx & Cov)|Result];[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(YBb h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
refine(YeGg G h t x z ev rec site args body ls rt o v _ _ M Fr(proj1(proj1(proj1 Bz)))
Run Good At Here En Body(Get x z site args body ls rt v At Here En Body Prior Rx Cov)).
- intros u w;apply(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns).
- intros stmt u w res Check Mu Fr0 St Action Flow0 R.
destruct(Ysx stmt u w ev rec 5 res Check Mu Fr0 St Action Flow0)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Action)as(D & _ & B & _).
exact(proj1(Older u w Mu D B(fun k I=>K k(in_or_app _ _ _(or_intror I)))W R)). }
left;destruct(YeGm h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data & Step).
split;[exact Data|].
exact(YkDM bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds sel Incl
h x z ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Early
ltac:(intros ->;discriminate Test)Bank Rx Cov).
Qed.
End QcMP.

Module Qc7W.
Import Qao.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import panLang.
Import QGw Q4W Q84 QaUx QaIr Qbwx QCE Qiw QY QT QaK Qap QaD QaV QeP Qj9 QdN QQ Qa6 Qai QJ Qcn QgK Qb4S QbZh QbAr Qaa QN Qaq Qar Qa3 QG Qaz Qby.
Import Qan5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcMO QoQ QmO QaCS QdI QcU QcC QbC Qas Qf3 Qac QahW.

Theorem YkDK input ctxt s0 k lower sys h bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache prior kbuf address lo items addr base cm cell dir floor packet stop(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let P:=fun x=>YbgR x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->88<=w2n ws ->
lower<=clock(snd(evaluate(Yz,sys))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word addr ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->YsB bs tx msg cache ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->Yf9 sel h ->P h ->
forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
P x ->G x ->YeO dir(w2n arr+128) (w2n tx)sel x ->G z.
Proof.
intros builder G P D start Sys At U Pair Work WS Low Cut Safe Ptr Cell M Ev Fr Kb Fit All Order Loc
Early Bounds Room Sub Incl Clear(_ & (_ & Ch) & _)x z site args body ls rt v Lex Here En Body(_ & Pl & _ & Read & _)Rx Covered.
pose proof(proj2(Ya9L h x(fun _=>True)site args(proj1 M)Logic.I
ltac:(unfold YlA;intros;exact Logic.I)Lex Here))as ->.
pose proof(Ya9N h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(YaRR x addr args body ls rt(YcV _ _ _ _(proj1 M)Lex)Target Here En)as(-> & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Hit.
destruct(YrP x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place & Prefix).
refine(YgQQ input ctxt s0 k lower sys c z bs pl rows n bo arr tx log buf msg fence first kb addr ws cache v
cell dir floor packet stop owns sel D(All _ _ Hit)Early Bounds Room Low Sys(Yn _ _ _ _ _ _ At Hit)
U Pair Work WS Prefix Place Loc Order(Yhx x c bs addr eq_refl Read)Arg Sub
(Ym8 _ _ _ _ x c eq_refl Covered)_ Incl
(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)Body Cut).
intros w q L;destruct(live_cache_unique c ws cache w q(proj1 Prefix)L)as(-> & ->).
exact(Clear ws cache(proj1 Ch)).
Qed.
End Qc7W.

Module Qb5g.
Import QaV.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import QGw Q4W Q84 QeD QCE Quw QY QT Qah QlJ QvU QaJl QR6 Qfq QeJ Qp7 QaK Qap QbQ Qaj Qba QuH QGB QaD Qj9 Qsb QaTW QdN QQ Qab Qai Qc8 QJ Qcn Qac Qag QgK Qb4S QcMf QcMg QaAs QP7 Qo7 Qaa QN Qaq Qar QG Qaz Qby Qad QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Import Qi0 QZ6 QcMP Qc7W QoQ QmO QbZh QaCS QdI QcU QbC Qas Q4W Qmk.

Theorem YeYV input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l a b
cell dir floor packet stop(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->Yab s ev ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
Yau s ->Ycx bs tx msg fence first s ev ->
w2n(YE bs)+64<=w2n log ->YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->Yf9 sel s ->YeO dir(w2n arr+128) (w2n tx)sel s ->
forall g y r,reached Yz s(Yh guestFn_op_sload)g ->Yl g=Yl s ->
evaluate(Yh guestFn_op_sload,g)=(r,y) ->Yaf r ->G g ->qbb g ev rec y /\G y.
Proof.
intros builder G D start Site Fetch Run X Fr Gap L U P Time Buf(Owner & _ & _ & address & lo & prior & _ & State & Fl & _)Links Target Buffer Bounds Room Sub Incl Clear Cover g y r Hit E Act Flow Init.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(After:w2n log+YH<=w2n tx)by lia.
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior State Fl)as(items & Rows & _).
destruct(YaDx input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head & _).
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)
as(_ & ws & cache & WS & Work & Floor & Loc & Placed & Prefix & _).
assert(Pl:Yn8 s ws cache kb bs pl rows n bo arr tx log builder msg fence first)by exact(conj Placed Prefix).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YaqT input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YaqS input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(Yu5 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
assert(Re:YfO s tx)by(split;apply Marks;cbn;tauto).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yoe s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YgC s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.

assert(Pg:YbgR g bs pl rows n bo arr tx log builder msg fence first ws cache kb first(n2w 0)address lo items addr hp).
{ refine(conj(YcK s g bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After E Rows)
(conj(YrP s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj(proj2(Ygl s g tx msg E)Re)(conj(Yhx s g bs addr E Read)_)))).
exists hp;split;[change(Yo(Yl g)hp);now rewrite E|lia]. }
refine(YkDL g y bs pl rows n bo arr tx log buf msg fence first ev rec kb a b r
ws cache first(n2w 0)address lo items addr hp cell dir floor packet stop owns sel Sub Room Bounds Incl Early Init
(Ym8 _ _ _ _ s g E Cover)ltac:(lia)ltac:(lia)Before Buffer After Loc Pg Mg Rg
(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg _ Q Act Flow).
refine(YkDK input ctxt s0 k lower s g bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache first(n2w 0)address lo items addr hp cm cell dir floor packet stop owns sel D Site Hit U P Work WS ltac:(lia)
_ Safe _ _ Mg(proj1(proj1(proj1(proj1 Q))))Fr Kg _ Sg Order Loc Early Bounds Room Sub Incl
(Y9U sel s g E Clear)Pg).
- rewrite Run;exact Time.
- change(Yj(Yl g)ev 112=Word cm);rewrite E;exact Ptr.
- change(Yj(Yl g)cm 32=Word addr);rewrite E;exact Cell.
- change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qb5g.

Module QccW.
Import QT QY QU.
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
Import QeD QajX QQC Qfq Qb8 Qan QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QafT QUk QW4 Qaa QaR QN Qaq QkW QacP QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qa5Z Qbl9 QYy Qu5 QaA QbC Qas QcU QcC QdZ QaCS QnF Qni QBl Qaz QfR Qcf QaV QdI Qac Qb8.

Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem YkEt input ctxt s0 k lower(h t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ygo start(Yh guestFn_op_selfbalance)h ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
Yaw h ev rec ->YG ev ->w2n rec+104<=w2n ev ->
YdG h bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first h ev ->
G h ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yaw t ev rec /\G t.
Proof.
intros D start builder U P(out & Init & Path)Nib SpongePl Pl(BL & LB & BA & AT & AF)GapKey St Fr Gap Ix T Rh Body Good Low.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YF<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
change(w2n Yy)with scratchStart in Cap;lia. }

refine(YaD3 _ h h t ev cm target r
(fun x=>Yaw x ev rec /\G x) (reached_root _ _)Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx & Rx);split.
+ change(Yaw(Yl y)ev rec);now rewrite Eq.
+ exact(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x y Eq Rx).
- intros stmt x y o fuel Check Mx(Stx & Rx)Step Flow.
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YSY x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(YZZ stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & H & _ & Max & _).
refine(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H _ _ Rx).
* intros i I;apply Keys;apply in_or_app;now right.
* intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
- intros en z v Site(mid & Fee & Eq)Arg Q Get.
pose proof(Yal4 h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom & B & Keys & Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YEf ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(YAN h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(YvE bs tx msg fence first en target
(Yk7 bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YFw true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yav7 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeK en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YHS input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Get _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YIs en z ev rec Fr Gap Gk High(proj1 Q))as Stack.

split;[exact Stack|].
assert(O:Ygo start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Site)). }
destruct(Yk7 bs tx msg fence first h en target Pass Key)as[Sep|Created].
+ refine(YdD1 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg _(proj1(proj2 Q))(proj2(proj2 Q))).
intros call dst R L Slot.
exact(Yc8Y call bs pl rows n bo arr tx log builder msg fence first dst target
(Yd8 call bs tx msg fence first _ owns R(fun p len H=>Cover p len(or_introl H)))L GapKey Slot Sep).
+ exact(YekF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg Created(proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End QccW.

Module Qbsj.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma account_frame s t:Yl t=Yl s ->Ready s ->Ready t.
Proof.
intros Same(A & St);split.
- exact(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t Same A).
- exact(YhF s t ev rec(f_equal(@Yx _)Same)St).
Qed.

Lemma YbTi(s t:S):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Ya0 t ev rec ->Ready s ->Ready t.
Proof.
intros M D B Keys W St((Reg & Links & Covered) & _).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
destruct(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t hp
M Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))(conj Reg Links))as(Rt & Lt).
split;[split;[exact Rt|split;[exact Lt|]]|exact St].
pose proof Covered as(h & parts & records & zones & ix & P & Frozen & Areas).
assert(h=hp)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P).
subst h.
refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp hp parts records zones ix
Covered Frozen M Ptr _(N.le_refl _)D B _ _ _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros b len Pick a C;apply W.
destruct(Areas b len Pick)as(_ & _ & End).
unfold YA in C;clear -C End TL MF Fst Limit Max;lia.
Qed.

Lemma YbBK stmt s t fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
evaluate(stmt,s)=(r,t) ->YaU r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow Init.
destruct(Ysx stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YbTi s t M D B(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))W St Init).
Qed.

Lemma account_operand s t:mapped s ->Yk5 s t ->Ya0 t ev rec ->Ready s ->Ready t.
Proof.
intros M(G & D & B & W);apply(YbTi s t M D B);[intros;now rewrite G|exact W].
Qed.

Theorem YeYM input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qas.builder_region)a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h(Yz7 ext)en ->reached QG.entry_call start(Yz7 ext)en ->lower<=clock z ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yz7 ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(account_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(account_frame l1 t F1)].
pose proof(account_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(account_frame l2 l1 F2).
pose proof(account_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(account_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(account_frame l3 l2 F3)].
pose proof(account_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YbBK chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(YbBK chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "c")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(Ycyw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 Rows4)). }
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yv6 ext)=Some([(strlit "addr",One)],(Yz7 ext,YON ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(Yv6 ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yhw(Yv6 ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(account_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(account_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(YbBK T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf
(account_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qbsj.

Module QcMQ.
Import Qcf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QavQ Q0R Qb3w Qasz QoH Qas QeL QY QU Qau Qcw QbQ Qaj Qm4 QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai QJ Qac QarY Qbcw Qbs Qaa QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qbsj.
Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem YkCW input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ready t \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ready u /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YbWA h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec l3 t F3
(YbBK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Ye6 u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(YbBK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Ye6 u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(Ycyw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 W4)).
Qed.
End Account.
End QcMQ.

Module QcMR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Q0R Q7K Qbnr Qom QoH QeL QY QT Qon QhS Qbex QZ QbQ Qxp QaV QhE Qbr Qp1 QQ QbS Qer QjM Qv3 Qab Qao QJ Qbv Qag QarY QUk QN QkW QdO QG Qet Qad Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qbsj Qcf Qew Qah QbM.
Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma YkCY(start x t o:S)root stack tail l(builder:Qas.builder_region)a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args YcX ls rt ->
evaluate(YcX,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M(N & (Xx & Res & Ox) & (_ & Links) & Handles)Bf Ba Enter Body.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

intros W;refine(YbTi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be _ Low(proj1 Sz)W).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yao(strlit "bal_accounts")YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Account.
End QcMR.

Module QcMS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Q0R Q7K Qbnr Qom QoH QeL QY QT Qon QhS Qbex QZ QbQ Qxp QaV QhE Qbr Qp1 QQ QbS Qer QjM Qv3 Qab Qao QJ Qbv Qag QarY QUk QN QkW QdO QG Qet Qad Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import HostMemory.
Import Qbsj Qcf QaVh Qis Qa3 Qd1 Qbv.
Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\Yab x ev /\Ready x.
Lemma YkCP(x z:S)args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros Mx(J & Buf & Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yak8 x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yio x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold Yj;apply High;unfold Ymm in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YbTi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x z Mx D B ltac:(intros;now rewrite G)Low(proj1(proj1(proj1 Jz)))Cell).
Qed.

Lemma YkCX(x z:S)r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I & Fp & K);pose proof(YSt h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YSt h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yej s t ev E Fp)(YbTi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t Ms D H ltac:(intros;now rewrite(f_equal snd E:globals t=globals s))ltac:(intros;now rewrite(f_equal fst E:memory t=memory s)) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u /\P u /\Yx y=Yx u /\memaddrs y=memaddrs u /\be y=be u).
assert(Shift:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w & Mw & Pw & Ew & Dw & Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w & Mw & Pw & Ew & Dw & Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I & Fp & K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YP _ _ _ _ Body Mu)|split;[|auto]].
exact(YkCP u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaU r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(YtX copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I & Buf & K).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yd9(effect_function YcE 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YsC y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Yr8 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(YbBK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End QcMS.

Module QccX.
Import Qb45 QVG QbPR Qcm QdI Qa6 Qaz.
Import Qu5.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.

Import Qa5Z QTN QhJ Qa2 QaA QbC QdZ QhK Qan Qaj QT.
Local Abbreviation getter:=(Yh guestFn_ext_code_of).

Example external_index_key:call_global_check(Yae false)
(enabled(YEu(Yae false)))getter=true.
Proof. vm_compute;reflexivity. Qed.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.

Theorem YcxR input ctxt s0 k lower h root stack tail l aa ak en z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ygo start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
reached QG.entry_call start getter en ->lower<=clock z ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early O Room Sub Site Time Ben Kaddr Body((Reg & Links & Covered) & St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N & Ien & _ & Ix & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).


destruct(YgQS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P Time Nib Sponge Pl Early Kaddr Hi Fit Body(conj Reg Links))as(Rz & Lz).
destruct Ix as(RM & Cache & Idx).
pose proof(proj1 Order)as Above.
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp & parts & records & zones & ix & Ptr & Frozen & Areas).
pose proof(proj1 Reg)as(h0 & os & fs & wm & H & _ & Max & _).
assert(h0=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(Yhk getter en z(w2n hp)v(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)
as(top & End & Grow & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+ destruct Frozen as(_ & (_ & Name & _) & _).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? & _ & (_ & NameZ & _) & _).
now rewrite Name,NameZ.
+ exact(YbD _ _(Yms _)_ external_index_key en z _(proj1 M)Body).
+ intros b len Pick a C.
destruct(Areas b len Pick)as(Own & Low & _).

pose proof C as(LowA & _).
refine(proj1(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia)RM Cache Idx Order Kaddr Hi Fit Body en a ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1 Reg)|split;[lia|exists b,len;auto]]].
- pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia)N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End QccX.

Module QccY.
Import Qu5.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.

Import Qa5Z QTN QhJ Qa2 QaA QbC QdZ QhK Qan Qaj QT.
Local Abbreviation getter:=(Yh guestFn_get_account).

Example getter_index_key:call_global_check(Yae false)
(enabled(YEu(Yae false)))getter=true.
Proof. vm_compute;reflexivity. Qed.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.

Theorem YeXd input ctxt s0 k lower h root stack tail l aa ak en z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n bs<=w2n arr+128 ->
Ygo start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
reached QG.entry_call start getter en ->lower<=clock z ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Base O Room Sub Site Time Ben Kaddr Body((Reg & Links & Covered) & St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N & Ien & _ & Ix & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

destruct(Yg2G getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v _
D U P Nib Sponge Pl Floor Arr O Site Body Time Room Sub Kaddr Hi Fit Reg Links)as(Rz & Lz).
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp & parts & records & zones & ix & Ptr & Frozen & Areas).
pose proof(proj1 Reg)as(h0 & os & fs & wm & H & _ & Max & _).
assert(h0=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(Yarg en z(w2n hp)v(proj1 M) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)
as(top & End & Grow & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+ destruct Frozen as(_ & (_ & Name & _) & _).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? & _ & (_ & NameZ & _) & _).
now rewrite Name,NameZ.
+ exact(YbD _ _(Yms _)_ getter_index_key en z _(proj1 M)Body).
+ intros b len Pick a C.
destruct(Areas b len Pick)as(Own & Low & _).
apply(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first
D Site U P Body Time ltac:(lia)_(or_introl(or_intror(conj Hi Fit)))Kaddr Ix owns(proj1 Reg)a).
split;[destruct C;lia|exists b,len;auto].
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(proj2(proj2 Ix))Key)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first sp D
Site U P Body Time N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))ltac:(lia)
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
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
Import BBCopy QjY Q0R QaVf QaTN Qa4j Qa5u Q7K QbGG Qas QY QT QU Qke Qm7 QhS QVG Qan QZ QbQ Qaj QaV QhE Qp1 Qj9 Qadp QQ QbZ Qa6 QbS Qab Qai Qao QJ Qag QarY Qcl3 Qcl4 QbPR QUk Qbs Qaa QN QG Qet Qaz Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QcMQ QcMR QcMS Qcf Qas.
Import QccX QVG QdI Qa6 Qaz.
Import Qu5.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.

Import Qa5Z QTN QhJ Qa2 QaA QbC QdZ QhK Qan Qaj QT.
Import QccY Qbsj QaVi.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.



Theorem YkxE input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ygo start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

fb=Yh guestFn_op_extcodecopy ->YdU h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->Yaf r ->lower<=clock z0 ->Ready h ->Ready z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early(out & Init & Path)Room Sub -> Copy Buf Bh Run Good Low Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n YF<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).

destruct(YkCW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room input ctxt s0 k YyH h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
unfold YyH in S,Rx.
destruct(Ykt _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(Y7v x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YGi x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(YcW x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YkCY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(Y7u start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(YfT h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaL in *;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yej y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(YhH _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YaVi input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:Yy2 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }

pose proof(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec y en Frame WatchY)as WatchEn.
assert(O:Ygo start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path In)). }
pose proof(YcxR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia)Ben Kaddr Body WatchEn)as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->
Yab w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y49 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl
(Y6A h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }

destruct(YkCX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yi0 z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End QccZ.

Module QaLx.
Import Qab.
Import Qao.
Import panProps.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaK QaV Qbr QQ Qbp QaH QcO Qcf QJ QaW Qac Q0g QcU QiU QN QbWO Qay QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qho Qc5 QblX Qnh Qgd Qgj.
Import asm.
Import extra.

 
Definition Y4N(n:N):funname*list(exp 64):=
match n with
|49=>(strlit "op_balance",[]) |59=>(strlit "op_extcodesize",[])
|60=>(strlit "op_extcodecopy",[]) |63=>(strlit "op_extcodehash",[])
|71=>(strlit "op_selfbalance",[]) |84=>(strlit "op_sload",[])
|85=>(strlit "op_sstore",[]) |93=>(strlit "op_tstore",[])
|240=>(strlit "op_create",[]) |241=>(strlit "op_call",[])
|242=>(strlit "op_callcode",[]) |244=>(strlit "op_delegatecall",[])
|245=>(strlit "op_create2",[]) |250=>(strlit "op_staticcall",[])
|255=>(strlit "op_selfdestruct",[])
|_=>(strlit "op_log",[Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])
end.

Definition Ye3i(n:N):option(funname*list(exp 64)):=
match YfR(n2w n)dispatcher with
|Some(_,Some(Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)))=>Some(f,args)
|_=>None end.
Example writer_routes:map Ye3i Yfi=map(fun n=>Some(Y4N n))Yfi.
Proof. vm_compute;reflexivity. Qed.

Lemma YlSZ n:List.In n Yfi ->Ye3i n=Some(Y4N n).
Proof.
generalize writer_routes;generalize Yfi as xs.
induction xs as[|a xs IH];[contradiction|].
cbn[map];intros Eq[<-|In];injection Eq as Head Tail;[exact Head|exact(IH Tail In)].
Qed.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let L:=fun s:state 64 F=> (Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s) /\Yce s.

Definition YUV(s:state 64 F)(byte:word 8)lower:=
let entry:=YaY s(w2w byte)in
let '(f,args):=Y4N(w2n byte)in
forall ls rt r z,QJ.entry_call entry f args(Ym9 f)ls rt ->
let call:=set_locals ls(dec_clock entry)in
reached Yz s(Ym9 f)call ->
evaluate(Ym9 f,call)=(r,z) ->Yaf r ->lower<=clock z ->L call ->L z.

Lemma handler_leaf s byte lower:
mapped s ->List.In(w2n byte)Yfi ->YUV s byte lower ->
Ycvu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s byte lower.
Proof.
intros M In Body;unfold Ycvu;cbv zeta;set(entry:=YaY s(w2w byte));intros steps dest fn args ret Route At res z E Flow Cut Live.
pose proof(YlSZ _ In)as W.
unfold Ye3i in W;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in W.
rewrite Route in W;destruct dest as[[[d|][h|]]|];try discriminate W.
injection W as W;unfold YUV in Body;rewrite <-W in Body;fold entry in Body.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look in E;[|injection E as <- <-;contradiction].
destruct(clock entry=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call entry fn args b ls rt)by(exists vs;auto).
pose proof(YCH _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Enter)as Name;subst b.
set(call:=set_locals ls(dec_clock entry)).
assert(Here:reached Yz s(Ym9 fn)call)
by(exact(YbQ _ _ _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Enter)).
assert(Start:L call)by(exact(YbLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns entry call eq_refl Live)).
fold call in E;destruct(evaluate(Ym9 fn,call))as[[out|]u]eqn:B in E;[destruct out as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-].
eapply(YbLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B I Cut Start)].
- injection E as <- <-.
eapply(YbLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B Flow Cut Start)].
Qed.
End Driver.
End QaLx.

Module QbPU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qh9 Qd6 Qbe Qa9B Qxu QPb QaVh QCE Qaqw Qbww QaGx Qa9C QaWQ Qas QY QT Qa2 Qy3 Qp7 QZ Qap Qij QaD QaV Qnf QQ Qa6 QEi QeV Qab Qd7 Qh7 Qcf QJ Qag QTD QclR QbHC QdM Qis QaS5 Qaa QN Qaq QtW Qa3 QG QBl Qaz Qby Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaCS Qcmc QcU QcC QdI QbC QnF Qub Qa6N QfR QFB QEK QaG Qac.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.


Theorem YeZd(start h t:state 64 F)ev rec kb r:
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(YE bs)+64<=w2n log ->Ybt h log ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
Ya0 h ev rec ->G h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
G t /\Ya0 t ev rec.
Proof.
intros builder M0 Site Fr Gap Kb Low Kgap KeyGap(J & Cap)Sk Order Live Init Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(After:w2n log+YH<=w2n tx)by lia.
assert(Fit:w2n kb+32<=scratchStart).
{ pose proof(proj1(proj1 Init))as(hp & _ & _ & _ & _ & _ & Max & Bl & Tl & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max;lia. }
assert(R:Yak h bs pl rows n bo arr tx log builder msg fence first)
by(exact(Yd8 h bs tx msg fence first _ owns(proj1(proj1 Init)) (fun b len A=>Cover b len(or_introl A)))).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Low Kgap)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ R Apart))as Rh.
pose proof(proj1 Live)as Ev.
assert(Owned:owns packet bytes)by(exact(Cover _ _(or_intror(conj eq_refl eq_refl)))).
set(P:=fun x=>G x /\Ya0 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & Current).
split;[|exact(YhF x y ev rec E Current)].
pose proof(proj1(proj1 Rx))as(top & _ & _ & _ & Ptr & _).
refine(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y top
Mx Owned Room D B Ptr _ _ Rx);intros;injection E as Mem Gl;[now rewrite Gl|now rewrite Mem]. }
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Init Live)Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).

split;[|exact StackZ].
pose proof(proj1(proj1 Rx))as(top & _ & _ & _ & Ptr & _ & Lim & _).
refine(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z top
(path_mapped _ _ _ _ M At)Owned Room D B Ptr(fun k I=>Keys k(List.in_or_app _ _ _(or_intror I)))_ Rx).
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(Gl & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).

split.
+ assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & _).
split.
* refine(Yc45 x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs)
(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp)by lia. refine(YMx x z bs tx msg fence first hp hp owns hp 0(w2n bs)
(proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yo;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
+ apply(Ybl7 x z ev rec Fr Current);[intros k _;now rewrite Gl|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & Gl).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
pose proof(Ybl7 x z ev rec Fr Current(YaeK x z args b ls rt o C En Body)
(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.

split;[|exact End].
refine(YkEU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start en z ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap ltac:(rewrite Gl;exact Sk)So _(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x en eq_refl Rx)Body).
unfold Ybt;rewrite Gl;exact(conj J Cap).
Qed.
End Driver.
End QbPU.

Module QwE.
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

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yf7J(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd6k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)Yfi ->
forall wide:word 64->N->Prop,(wide=owns \/YMw a(w2n op) \/List.In(w2n op)Ynv) ->
(forall p len,owns p len ->wide p len) ->
YUV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).

Lemma YGv start s lower:
mapped s ->Yf7J start s lower ->
YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros M Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
exact(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower
(path_mapped _ _ _ _ M At)Writer
(Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl)).
Qed.
End Driver.
End QwE.

Module QwG.
Import QbC Qaa.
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

Import QlJ QuH QGB QbPU QwE QaLx QEK QA1 QG Qap Qaz QaD Qac Qc5.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yf7i(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd6k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)Yfi ->w2n op<>93 ->
forall wide:word 64->N->Prop,(wide=owns \/YMw a(w2n op) \/List.In(w2n op)Ynv) ->
(forall p len,owns p len ->wide p len) ->
YUV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).


Theorem YGx input ctxt s0 k head lower stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
bytes=w2n stop-w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->YbH bs tx log bo arr floor ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
Yf7i start head lower ->
Yf7J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root Size Base Room Bounds Journal Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
destruct(N.eq_dec(w2n op)93)as[Byte|Ne].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl). }
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Origin as(pre & Past & On & Cut & Same & Hist & _).
pose proof(Journal pre(Ycf head pre Past))as Names.
assert(J:Ybt a log)by(unfold Ybt;rewrite(f_equal globals Same:globals a=globals pre);exact Names).
pose proof(proj1(proj1(proj1 Live)))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yj5 input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yzs input ctxt s0 k a bs tx log D M Site Bs Ts(proj1 J)BT)as KeyGap.
unfold YUV;rewrite Byte;cbn[Y4N];cbv zeta.
intros ls rt r z Enter Call Run Flow Cost(Reg & ev & rec & Fr & Small & Gap & Stack).
assert(Name:Ym9(strlit "op_tstore")=Yh guestFn_op_tstore)by(vm_compute;reflexivity).
rewrite Name in Call,Run.
unfold L,G in *;rewrite Size in Reg|-*.
destruct(YeZd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p len R=>Incl p len(Base p len R))Room Bounds start _ z ev rec kb r M
(Yn _ _ _ _ _ _ Site Call)Fr Gap Key Lo Hi KeyGap J K0 Order Stack Reg Run Flow)as(Result & End).
exact(conj Result(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap End)))))).
Qed.
End Driver.
End QwG.

Module QcMT.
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

Import QuN QaEH QaYN Qxu QLx QVS QY QT QU Qjf Qfq QeJ Qga QaK QZ Qap QaE QbQ QaV Qbr Q19 Qaco Qab4 QQ QbS Qbp Qa1T QJ Qbv Qac Qag QaS QiU Qaa QN QG QgS Qet Qaw.
Import Qbwz QbS0 Qatc Qad Qae.
Import QbXT QaxW Qcf QeO Qel QhH QaH Qay Qb8.
Import QaR QaMW QcK QbA Qavd BBCopy QaSH.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.


Import Qab QcKB QGm QbM Qew Qah Qf7 Q8s QdL QcO Qgp Qa5W QaOL QaG5 QcU QSr QakC QcC Qaq.

Local Example log_directory_checks:
forallb(entry_ok(strlit "bal_accounts")YgW)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")YgW(Yh guestFn_op_log)=true /\
forallb(entry_ok(Yae false)YgW)(functions guestAst)=true /\
keeps_key(Yae false)YgW(Yh guestFn_op_log)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Section Log.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Theorem YkDO(start a t:state 64 F)ev rec l nt r:
mapped start ->reached QG.entry_call start(Yh guestFn_op_log)a ->
Ya a(strlit "ntopics")nt ->w2n nt<=4 ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw a ev rec ->YK4(Yl a)ev rec l ->
Ycp a ev rec ->Yj a ev 88=panSem.Word l ->
Yjs a bs tx msg fence first ev ->
Yab a ev ->Y7 a ->YdU a ->
Yx0 a dir(w2n tx) ->
evaluate((Yh guestFn_op_log),a)=(r,t) ->Yaf r ->G a ->G t /\Yce t.
Proof.
intros M Site Nt Nb Fr Low Gap St Logs Full Slot Res Buf A Copy Limit Call Flow((Group & Catalog) & Links).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Group as(hp & os & fs & wm & L).
change(YFq a bs tx msg fence first hp os fs wm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & LimitHp & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
pose proof(YfsI a ev rec l bs tx msg fence first hp owns Full Slot Res Group H)as Storage.
set(Q:=fun c=>w2n c+8<=w2n tx \/YaOb a hp bs tx msg owns c)in *.
pose proof Storage as(data & count & cap & _ & Hi & _ & _ & _ & _ & _ & _ & Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c W;exact(proj1(Cells c W))).
pose proof(proj1(proj1 St))as Ev.
destruct(Yub a ev Buf A(Copy ev Ev))as(H32 & G64 & Gas & AlignLen & _).
assert(Aligned:Ydp a ev)by(eexists;exact(conj H32 AlignLen)).
pose proof(YeGM start a ev rec l nt _ _ hp Q H Hi Below M Site Ma Fr Gap Nt Nb Ev A
(Ybo a ev 16)G64 Gas)as Body.
assert(Lf:YaU r)by(destruct r;[exact Flow|contradiction Flow]).
assert(L0:Y1p a ev rec l a).
{ split;[exact(conj St Logs)|].
split;[exact Buf|split;[exact A|split;[intros c _;reflexivity|]]].
split;[exact(conj St Aligned)|apply N.le_refl]. }
assert(Init:log_guard a ev rec l(w2n hp)Q a).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YbAR|exact Storage]. }
destruct(Body a r t(reached_root _ _)Init Call Lf)as(((Sz & _) & _ & Arena & _) & Bs & Ts & Keep & High & top & Le & _ & _ & _ & _ & Pt & Lim & _).
destruct Arena as(v & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Align & _).
unfold Yo in Pt;rewrite Hh in Pt;injection Pt as <-.
pose proof(proj1 Sz)as Stack.
assert(Span:w2n hp<=w2n v<=w2n Yy)by exact(conj Le Lim).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Cold:forall c,YhQ bs tx msg(os++fs)c ->memory t c=memory a c).
{ intros c C;apply Keep;right;exists os,fs,wm;do 4(split;[assumption|]).
destruct C as[B|[T|[Msg|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
split;[|exists ev,rec;auto].
split.
- split.
+ apply(YaDG a t bs tx msg fence first hp v _ Group H Hh Align Span Bs Ts Dom Byte).
intros o f w O F0 W G0 c C;apply Keep;right;exists o,f,w;auto.
+ destruct Limit as(h & parts & records & zones & D & Read).
assert(h=hp)by(pose proof(proj1 D)as P;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
pose proof Catalog as(q & ps & rs & zs & old & fresh & ix & PtrQ & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
assert(q=hp)by(unfold Yo in H,PtrQ;rewrite H in PtrQ;now injection PtrQ).
subst q.
destruct log_directory_checks as(C & K & I & J).
refine(YbrU a t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp v os fs wm(w2n tx)parts records zones ix
Ma Catalog L Cold Hh(proj1 Span)
(Yao _ _ C((Yh guestFn_op_log),a)(proj1 Ma)K _ _ Call)
(Yao _ _ I((Yh guestFn_op_log),a)(proj1 Ma)J _ _ Call)Dom Byte
(ex_intro _ hp(conj D(conj Read(conj Name Ready))))_).
intros b len P c Cell;apply Keep;left.
assert(Fit:w2n b+len<=w2n tx)by(destruct P as[P|P];[exact(proj1 Read b len P)|exact(proj2 Read ix Name Ready b len P)]).
unfold YA in Cell;lia.
- exact(Ya7e a t bs tx msg fence first hp v os fs wm owns L Cold Hh(proj1 Span)
(eq_trans Bs BG)(eq_trans Ts TG)Dom Byte Links).
Qed.
End Log.
End QcMT.

Module QbUi.
Import Qaa.
Import Qfq.
Import QU.
Import QT Qf7 QZ.
Import QaR.
Import QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qatc Qavd Quj QaJS Qb9 QGm QY Qgw QeJ QcK QaK Qcc QbQ QQ QbS Qab Qkv Qxg QJ Qac Qag QatZ Q3O QV4 Qmz QGU QeX QjA QN QG Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaEH Quj QdA Qc5 Qb8 Qap QaE Qgp Qus QcMT QaLx Qbp.
Import lemmas.
Import asm.
Import list.
Import extra.

Lemma Yjxk(a:S) (op:word 8)ls rt:
mapped a ->160<=w2n op<=164 ->
let s:=YaY a(w2w op)in
QJ.entry_call s(strlit "op_log")
[panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]
(Yh guestFn_op_log)ls rt ->
exists nt,Ya(set_locals ls(dec_clock s))(strlit "ntopics")nt /\w2n nt<=4.
Proof.
intros M Range s(vs & Args & Code & _).
assert(Op:Ya s(strlit "op")(n2w(w2n op)))by reflexivity.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w(w2n op)-n2w 160:word 64)%w).
assert(Tval:w2n topics=(w2n op)-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w(w2n op):word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(bound:=(FEMPTY |+ (strlit "ntopics",ValWord topics)) : fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yi(strlit "op_log")[ValWord topics]=Some((Yh guestFn_op_log),(bound,One))).
{ assert(Fn:FLOOKUP Yi(strlit "op_log")=Some([(strlit "ntopics",One)],((Yh guestFn_op_log),One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs : mlstring*shape => eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(extra.OPT_MMAP(eval s)args=Some vs)in Args;rewrite A in Args;injection Args as <-.
assert(Cs:code s=Yi)by exact(proj1 M). rewrite Cs,Look in Code;injection Code as <- <-.
exists topics;split;[reflexivity|rewrite Tval;lia].
Qed.

Theorem YeOV(start pre a:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(op:word 8)lower:
mapped start ->reached QG.entry_call start Yz a ->
List.In(w2n op)YmA ->Yl a=Yl pre ->
YbL start pre ->Yt4 start pre ->YrE pre msg ->
Yrv pre bs tx msg fence first ->Y7 pre ->YdU a ->
Yx0 pre dir(w2n tx) ->
YUV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower.
Proof.
intros M Site In Same(ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _)Full Floor Own Arena Copy Limit.
assert(Chain:YaK pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz pre ev rec X)as Low.
pose proof(proj2(Yir start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Name:Y4N(w2n op)=(strlit "op_log",
[panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])).
{ destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
unfold YUV;rewrite Name;cbv zeta.
intros ls rt r z Entry Call Run Flow Cost(Reg & _).
assert(Body:Ym9(strlit "op_log")=Yh guestFn_op_log)by(vm_compute;reflexivity).
rewrite Body in Entry,Call,Run.
destruct(Yjxk a op ls rt(path_mapped _ _ _ _ M Site)Range Entry)as(nt & Nt & Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Eq:Yl en=Yl pre)by exact Same.
refine(YkDO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start en z ev rec l nt r
M(Yn _ _ _ _ _ _ Site Call)Nt Small Fr Low Gap _ _ _ _(Ysf pre en bs tx msg fence first ev Eq Res)
_ _ Copy(Yzy pre en dir _ Eq Limit)Run Flow Reg).
- change(Yaw(Yl en)ev rec);now rewrite Eq.
- rewrite Eq;exact(Yazm pre ev rec tail l Fr Inv).
- change(Qf7.Ycp(Yl en)ev rec);rewrite Eq;exact(proj1(proj1(proj2 Inv))).
- change(Yj(Yl en)ev 88=panSem.Word l);rewrite Eq;exact(proj2(proj2(proj2 Inv))).
- change(Yab(Yl en)ev);now rewrite Eq.
- change(Y7(Yl en));now rewrite Eq.
Qed.
End QbUi.

Module QwJ.
Import QmO.
Import QwG QbUi QcL Qau Qai.
Import QbC Qaa.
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

Import QlJ QuH QGB QbPU QwE QaLx QEK QA1 QG Qap Qaz QaD Qac Qc5.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yf7h(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd6k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)Yfi ->w2n op<>93 ->~List.In(w2n op)YmA ->
forall wide:word 64->N->Prop,(wide=owns \/YMw a(w2n op) \/List.In(w2n op)Ynv) ->
(forall p len,owns p len ->wide p len) ->
YUV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).


Theorem YGw input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
Yf7h start head lower ->
Yf7i bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root U P Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl.
destruct(classic(List.In(w2n op)YmA))as[InLog|Outside].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl). }
destruct Origin as(pre & Past & On & Cut & Same & Hist & ((Bank & _) & (Full & Floors & Owner & _) & _) & _ & Copy & Limit & _).
pose proof(YlZ start pre Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Root(Ycf head pre Past))ltac:(lia))as Arena.
exact(YeOV start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide op lower
M(Yn _ _ _ _ _ _ Root At)InLog Same Bank Full Floors Owner Arena(Copy(or_intror InLog)) (Y21 _ _ _ _ _ Limit)).
Qed.
End Driver.
End QwJ.

Module Qcc0.
Import QccX QVG QdI Qa6 Qaz.
Import Qu5.
Import Qag QdO QbM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY Qkh Qaa3 QYm QavQ QPb Qasz Qas QeL QU Qke Qm7 Qau Qan QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ QeR Qac QafT Qbcw Qaa QaR QN QkW QG QBl Qvr Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QnF QmO Qbe6 QcU QcC Qni Qaq Qad.

Import Qa5Z QTN QhJ Qa2 QaA QbC QdZ QhK Qan Qaj QT.
Import QccY Qbsj QaVi.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\Ya0 s ev rec.


Theorem YkxC input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ygo start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->Yaf r ->lower<=clock z ->Ready h ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early(out & Init & In)Room Sub Kind Bh Run Good Time Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h(Yh guestFn_get_account)en ->
reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->
Ready en ->Ready t).
{ intros en t v a b Site.
refine(YeXd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)_ Room Sub).
exists out;exact(conj Init(Qaa.Yn _ _ _ _ _ _ In Site)). }
destruct Kind as[->|[->| ->]].
- exact(YeYM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ YCA YjM false h z r lower root stack tail l _ aa ak
D op_balance_shape(proj1 account_tails_checked)YxT Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(YeYM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ QjY.hash_tail YjM false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape(proj2 account_tails_checked)YxT Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(YeYM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ size_tail YBq true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site.
refine(YcxR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early _ Room Sub).
exists out;exact(conj Init(Qaa.Yn _ _ _ _ _ _ In Site)).
Qed.
End Account.
End Qcc0.

Module QwV.
Import QccS.
Import QbZw.
Import QccT Qgx.
Import QccU QV4 Qkv Quj.
Import QccV.
Import Qi0 Qb5g QoQ.
Import QvG QccW Qot QeD Qdp.
Import QccZ QbQ.
Import Qht Qa6.
Import QaV.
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
Import QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB QcO Qsl Qcf QJ Qac Qag QaOO Qgp Qajx QnF QjU QiS Qmz QcU Qic QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import QwJ Qcc0 Qu5 QjY QdZ Qan Qeg.
Import QmO.
Import QwG QbUi QcL Qau Qai.
Import QbC Qaa.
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

Import QlJ QuH QGB QbPU QwE QaLx QEK QA1 QG Qap Qaz QaD Qac Qc5.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Theorem YGu input ctxt s0 k head lower stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start driver head ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->Ya9 start pl ->
w2n YF<=w2n pl ->w2n pl<=w2n bs ->YbH bs tx log bo arr floor ->
bytes=w2n stop-w2n packet ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YiM head msg owns ->
Yf7h bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start(out & Init & In)U P Nib Sp Pl Bounds Size Room Base Query a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl.
assert(Kind:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/(w2n op=244 \/w2n op=250) \/w2n op=255 \/w2n op=85 \/w2n op=84 \/w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60).
{ clear -Writer Ne Outside.
cbn[Yfi YmA List.In]in Writer,Outside.
repeat destruct Writer as[W|Writer];try contradiction;rewrite <-W in *;try contradiction;tauto. }
destruct Origin as(pre & Prefix & On & Cut & Eq & History & Heads & Storage & Copy & Limit & sel & ReadSel & Clear & Pick).
destruct Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & Jcap).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yk0 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.

pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(Yzs input ctxt s0 k a bs tx log D M
(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Bs Ts Jname Fit)as Gap.
assert(Order:Yah bs tx)by(split;[apply YlI|];lia).
assert(Small:scratchStart<=w2n rec).
{ destruct(proj2 Live)as(p0 & r0 & _ & Low & _ & _ & Cr & _).
rewrite(proj1(proj2(proj1 Entry)))in Cr;now injection Cr as <-. }

assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Fresh].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(YtT head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(YeYR(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfS bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl
)as Handler.
unfold YUV;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[Y4N];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_create")=Yh(Yaz 240))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_create2")=Yh(Yaz 245))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(YeYY(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfS bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl
)as Handler.
unfold YUV;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[Y4N];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_call")=Yh(Yaz 241))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_callcode")=Yh(Yaz 242))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Quiet|Kind].
{ assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(YeY0(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl
)as Handler.
unfold YUV;rewrite Size.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[Y4N];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_delegatecall")=Yh(Yaz 244))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg & _).
assert(Name:Ym9(strlit "op_staticcall")=Yh(Yaz 250))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[IsDestruct|Kind].
{ assert(Fetch255:eval a Yan=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
unfold YUV;rewrite IsDestruct;cbn[Y4N];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg & _).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Ym9(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(YeYS input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch255 E Xa Fr Space(proj2 Links)U P
(proj2(proj1 Live)) (YfS bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz & Stack).
rewrite <-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
destruct Kind as[IsStore|[IsSload|[Self|Kind]]].
{ assert(Fetch85:eval a Yan=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
unfold YUV;rewrite IsStore;cbn[Y4N];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg & _).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Ym9(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(YeY8 input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail)ws dir floor packet stop wide sel D
(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch85 E Xa Fr Space(proj2 Links)U P
(proj2(proj1 Live)) (YfS bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ In At)))Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz & Stack).
rewrite <-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
{ assert(Fetch84:eval a Yan=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
unfold YUV;rewrite IsSload;cbn[Y4N];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg & _).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Ym9(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
destruct(YeYV input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D
(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ In At))Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old
(proj2(proj1 Live)) (YfS bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
call z res Site eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )]. }
{ unfold YUV;rewrite Self;cbn[Y4N];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg & _).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Ym9(strlit "op_selfbalance")=Yh guestFn_op_selfbalance)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
assert(O:Ygo start(Yh guestFn_op_selfbalance)call).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ In(Yn _ _ _ _ _ _ At Site))). }
destruct(YkEt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p len R=>Incl p len(Base p len R))Room input ctxt s0 k lower call z ev rec res
D U P O Nib Sp Pl Bounds ltac:(lia)Entry Fr Space
(Yfh a call _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Handles))
(YfS bs tx msg fence first pre call ev Eq Target)Reg Run Good Tz)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1 St))))]. }
assert(Whole:forall f,(Ym9 f=Yh guestFn_op_balance \/Ym9 f=Yh guestFn_op_extcodehash \/Ym9 f=Yh guestFn_op_extcodesize) \/ (Ym9 f=Yh guestFn_op_extcodecopy /\w2n op=60) ->
forall ls rt r z,QJ.entry_call(YaY a(w2w op))f nil(Ym9 f)ls rt ->
let call:=set_locals ls(dec_clock(YaY a(w2w op)))in
reached Yz a(Ym9 f)call ->
evaluate(Ym9 f,call)=(r,z) ->Yaf r ->lower<=clock z ->
(Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes /\Yau call) /\Yce call ->
(Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes /\Yau z) /\Yce z).
{ intros f Body ls rt res z Enter call Site Run Good Tz((Reg & Cl) & _).
assert(Ba:Yb6 a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak a)
by exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj(proj1 Entry)(proj2 Links))Handles))).
destruct(YfT a a call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl Ba)
as(_ & (Xc & Rc & _) & LF & Ic).
assert(Bc:Yb6 call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak call)
by exact(conj Nest(conj(conj Xc(conj Rc(fun _ _=>eq_refl)))(conj LF Ic))).
rewrite Size in Reg|-*.
pose proof(Ym8 dir _ _ _ pre call Eq Limit)as Read.
assert(O:Ygo start(Ym9 f)call).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ In(Yn _ _ _ _ _ _ At Site))). }
destruct Body as[Body|(Body & Byte)].
- destruct(YkxC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak(Ym9 f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room
(fun x len R=>Incl x len(Base x len R))Body Bc Run Good Tz
(conj(conj Reg(conj Cl(YMX call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz & Cz & _) & St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(BufC:Yab call ev)by(change(Yab(Yl a)ev);now rewrite Eq).
assert(CopyC:YdU call)by(exact(Copy(or_introl Byte))).
destruct(YkxE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak(Ym9 f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room
(fun x len R=>Incl x len(Base x len R))Body CopyC BufC Bc Run Good Tz
(conj(conj Reg(conj Cl(YMX call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz & Cz & _) & St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
unfold YUV;destruct Kind as[Byte|[Byte|[Byte|Byte]]];rewrite Byte;cbn[Y4N];cbv zeta.
- apply(Whole(strlit "op_balance"));left;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodehash"));left;right;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodesize"));left;right;right;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodecopy"));right;split;[vm_compute;reflexivity|exact Byte].
Qed.
End Driver.

Lemma Y5u {F}(head:state 64 F)msg(small large:word 64->N->Prop):
YiM head msg small ->(forall b len,small b len ->large b len) ->
YiM head msg large.
Proof.
intros Root Ext key K;destruct(Root key K)as(Fit & Query).
split;[exact Fit|intros a W].
destruct(Query a W)as(p & len & R & C);exists p,len;exact(conj(Ext p len R)C).
Qed.
End QwV.

Module Qaf7.
Import Q3d.
Import QayU Qim.
Import QLg Qac4 QlE QaI QNj Qcb Qaq.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ.
Import Qbx QMQ.
Import QLT QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.
Import Qx6 QhO.
Import Qus QF9 QaR.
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

Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YiuN(sys:S)bs tx arr low:
Ya3N sys bs low ->
Ykhs sys bs tx arr(fun q=>forall c len,YV q c len ->w2n low<=w2n c).
Proof.
intros(bw & Name & Term)z h0 previous prior oldTx oldOwn Top Limit Inners Slot Dom Byte Keep q I Width Ready Hit Clear c len Seg.
destruct Top as(_ & _ & _ & _ & _ & Rows & _ & Good & _).
destruct(Yz6 _ _ _ Rows(Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & Ib & (_ & Field) & _).
change(Yj z bs 32=panSem.Word(Yv br))in Field.
rewrite Slot,Field in Name;injection Name as <-.
pose proof(Keep br(in_or_app _ _ _(or_introl Ib))(Good br Ib))as Same.
assert(Live:Yay sys h0 br).
{ destruct(Good br Ib)as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Yfr z sys h0 h0 _ _ _(table_lanes br)_ Contents
(N.le_refl _)Key eq_refl Dom Byte Same). }
destruct(Y59 sys z h0 br _ _ Live Term(eq_sym Dom)
(fun b n a Sg InCell=>eq_sym(Same b n a Sg InCell)))
as(ns & nx & (_ & Nodes) & (_ & Next) & Values).
destruct Hit as(tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value).
rewrite Field in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value)
(Ytj z h0 q c len(YaO z h0 q Ready)Seg)).
Qed.
End Qaf7.

Module QaAG.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ.
Import Qbx QMQ.
Import QLT QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.
Import Qx6 QhO.
Import Qus QF9 QaR.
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

Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
End QaAG.

Module QahN.
Import Qad.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import QUD QSk QNj Qcb Qar QY QaI Qlq Qmr Q7N Qi4 QZ.
Open Scope N_scope.

 
Lemma Yk46(s sys:state 64 HostMemory.HostMemory)bs hp tx:
Yc2C s sys bs hp ->Yo sys tx ->w2n hp<=w2n tx ->
exists bound,YhR sys(YcO(YOb bound)) /\
forall q,Yy3 s bs(Yv q) ->Yay s hp q ->
forall c len,YV q c len ->w2n bound<=w2n c.
Proof.
intros(bound & dir & (_ & bw & Slot & ns & nx & (_ & Nodes) & (_ & Next) & Values) & Low & Reads)H Le.
exists bound;split.
- refine(Ykhi sys dir bound Reads _).
intros p P;unfold Yo in H,P;rewrite H in P;injection P as <-;lia.
- intros q(tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value)Ready c len Seg.
rewrite Slot in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value)
(Ytj s hp q c len(YaO s hp q Ready)Seg)).
Qed.
End QahN.

Module Qa18.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import QaA Qb9 Qas QbC QaRd Qyn Qa5D QEJ Qac Qix Qd2 Qh5 QaR Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem Yaxw(x tailfin before b:S)bs pl rows n bo arr tx log buf msg fence first packet stop(extra:word 64->N->Prop)c len:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YZ x bs tx msg fence first(fun p k=>owns p k \/extra p k) ->
Yb1 x tailfin bs tx msg fence first ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
Yl b=Yl before ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
extra c len ->
YZ b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=len)).
Proof.
intros owns Live Pass Db Bb Keep Keys Frame Room Size Seg.
set(ext:=fun p k=>owns p k \/extra p k).
pose proof(Pass ext Live)as T.
pose proof T as(h & os & fs & ws & H & A & Max & BL & TL & MF & _).
assert(Own:ext packet(w2n stop-w2n packet))by(left;right;auto).
pose proof(YaxA tailfin before bs tx msg fence first ext packet _ T Own
ltac:(lia)ltac:(lia)ltac:(lia)Room ltac:(pose proof(w2n_lt stop);lia)
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto))
(Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Pub.
refine(Yd4 b bs tx msg fence first ext _ _
(Ya1 before b bs tx msg fence first Frame ext Pub)).
intros p k[O|[-> ->]];[now left|now right].
Qed.
End Qa18.

Module Qa3o.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QUD QLT QdM QtA QqW Qaz QgA Qbx Qaq Qar QY QZ Qi4.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
End Qa3o.

Module Q3V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QdV Qem QT QNj QU QQ QD2 QDw QqJ QdM QN QPz Qar Qaz Qi4 Qad Qeu Qcb.
Import QcP QlT QF9 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YAP(sys:S)bs tx arr(owns:word 64->N->Prop)b len :=
owns b len \/exists q,target_clear sys bs tx arr q /\YV q b len.

Theorem Y10(sys head:S)bs tx arr msg fence first owns:
88<=w2n bs ->account_snapshot sys head bs tx ->Yau head ->
Ybx head msg ->YaR head bs tx msg fence first owns ->
YaR head bs tx msg fence first(YAP sys bs tx arr owns).
Proof.
intros Low Snap Links(Aa & Ak)
(hp & old & fresh & warm & Ptr & Al & Max & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
pose proof(proj1(Links bs tx B T))as Floor.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k[Owner|(q & Clear & Seg)]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(proj1 Clear b len Seg)as(_ & _ & End).
pose proof(Ytj head hp r c k
(YaO head hp r R)Piece)as Above.
apply in_app_or in I as[Peer|Hot].
+ apply in_app_or in Peer as[J|J].
* assert(Ready:forall z,List.In z old ->Yay head hp z).
{ intros z Z;exact(proj1(proj1 Group z(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Z)))))). }
destruct(proj2(proj2(proj2 Clear))head Snap hp old Bl Ready r J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(YajF _ _ _ _ Tr J)as(spec & Member & (_ & Slot) & _).
pose proof(Floor spec(Yv r)Member Slot);left;lia.
+ pose proof(YH9 head msg warm W Aa Ak r Hot);left;lia.
- intros b len[Owner|(q & Clear & Seg)];[exact(Bounds b len Owner)|].
destruct(proj1 Clear b len Seg)as(L & Size & End);lia.
Qed.
End Q3V.

Module QaVz.
Import QaqX.
Import Qk2.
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
Import Qbb QY QMQ Qa9 QBr Qx6 QTr QN QPz Qar Qare QaO Qcb.
Import Qy0 QdM Qyo Qi4 QZ Qa4 QaR Qaq QaG QbW Qad Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YakK t before bs pl rows n bo arr tx log buf msg fence first packet stop:
YlU t before bs pl rows n bo arr tx log buf msg fence first packet stop ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
account_snapshot t before bs tx.
Proof.
intros((h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & (Gr & _) & _) &
Dom & Byte & Write & _)Low Size.
pose proof(w2n_lt stop).
assert(Slots:forall i,i<=72 ->Yj before bs i=Yj t bs i).
{ intros i Bound;unfold Yj;apply Write.
intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Keep:forall q,List.In q os ->Ybb t h q /\Yb0(YV q)t before).
{ intros q I.
destruct(Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(R & Apart).
split;[exact R|];intros b k a Seg Cell.
pose proof(Apart packet(w2n stop-w2n packet)b k(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply Write;intros i Bound Eq;subst a.
unfold YA in Cell;unfold YS in Away;rewrite Yq in Cell by lia;lia. }
exact(Y1i t before bs tx h os Dom Byte Bl Slots Keep).
Qed.
End QaVz.

Module Q7Z.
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

Lemma Y3x {F}(s:state 64 F)bs msg(owns:word 64->N->Prop):
(forall ev,YD s ev ->Yj s ev 112=Word msg) ->
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\Yj s msg 32=Word ptr) ->
w2n msg+40<=scratchStart ->
owns(n2w 88:word 64)(w2n bs+80-88) ->
YiM s msg owns /\
(YmQ(YcY s) ->Yob s bs msg(YcY s)) /\
YmD owns s.
Proof.
intros Ptr(key & Low & High & Name)Fit Area.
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
End Q7Z.

Module QaGE.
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
Import Qb2 QxM Qew QT Qah QeB QbM Qe3 Qej Qai Qaf QJ Qac Qqh QN QG QUZ Qlz.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Example directory_checks:
keeps_key(strlit "bal_accounts")YgW YkD=true /\
keeps_key Ybz YgW YkD=true /\
keeps_key(strlit "bal_accounts")YgW body=true /\
keeps_key(Yae true)YgW YkD=true /\
forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Lemma Yi4Q input ctxt s0 k beacon u sys args lower p head dir buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW beacon ->
reached YkD beacon Yke u ->Yyx args u sys ->
reached QG.entry_call start body sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached body sys p head ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->w2n dir<=w2n buf /\
(forall ix,FLOOKUP(globals sys)(Yae true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix /\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Ent Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YajB input ctxt s0 k sys lower D Root Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & Site & Frame & _ & _ & _ & _ & _ & _ &
tab & key & hp & _ & _ & _ & _ & Key & Init).
cbn[initialized_builder_tables Yvp builder_name builder_size builder_stride]in Init.
destruct Init as(next & Tab & T & _ & stor & _ & Nxt & _ & last & Stor & Len & _ & High).
assert(b=beacon)by exact(YfZ start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(Yl first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(Yl first))Ybz=Some(ValWord key))in Key.
change(FLOOKUP(globals(Yl first))(Yae true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A & B & S & K & Closed).
rewrite(proj2(Yam _ _(proj1 accounts_key_preserved)_ _ _ _(YN _ _ C _ _ Root)S Path))in Name.
destruct Ent as(vs & fn & ls & rt & _ & _ & ->).
change(FLOOKUP(globals u)(strlit "bal_accounts")=Some(ValWord dir))in Name.
change(FLOOKUP(globals u)Ybz=Some(ValWord buf))in Buf.
pose proof(YN _ _ C _ _ Beacon)as CB.
rewrite(proj2(Yam _ _(proj1 accounts_key_preserved)_ _ _ _ CB A Hist))in Name.
rewrite(proj2(Yam _ _(proj1 builder_key_checks)_ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)Ybz=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as <-;rewrite Buf in Key;injection Key as <-.
split;[lia|intros ix Ix].
change(FLOOKUP(globals u)(Yae true)=Some(ValWord ix))in Ix.
rewrite(proj2(Yam _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(Yae true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as <-;lia.
Qed.
End QaGE.

Module QaT1.
Import QbHz QqJ Qi4.
Import QdM QBr Qy0 Qk2 Qar Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QgD Qadd Qb2 QbR Qas QY QT QU Qb7 Qau QbC QZ QkV Qaj Qej Qbxu QNI QFx QQ QaQ Qyu Qab Qai QfU Qa0X Qaf QagQ QJ QaW Qa5n Qac Qag Qqh QaXd QccB Qft Qaa QN QiN QG QUZ Qa1Q Qbm8 Qa4C Qbl QU5 QcC.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold Yj in *;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r(Base & Width & Wide & Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+ refine(Ylh y x hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros;now rewrite Mem.
+ unfold Yj in *;now rewrite Mem in Slot.
Qed.
End QaT1.

Module Qa1p.
Import QlT.
Import Q4F Qaq.
Import QaR QTD QdM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX QaA QbR QCy Qas QY QagH QT QU Qb7 QbC Qan QaE QaI QaQ Qa6 QmN Qbt Qai QbCN Qa0X QagQ QJ Qa5n Qac QcP Qft Qaa QN QG Qrk QbJ Qa4C QU5 Qsw.
Import QcwL QccA QeW Qaz Qapv QaW QcwM QaFA QbXi QeG QaB Qar QkO Qcx QdU Qcl QaM Qabe.
Import QaAF QalI Qaj1 Qye QcU Qb4e QcO Qad Qaf.
Import QhH QaJZ Qage Qbl QNI QcC Qqh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qcj QbA QZ QcMs Qbm9 Q4B Qbna QcbH Qcf Qcaj Qapd Qctt QbK QZd Qaj Qab QQ Qbh.

Theorem Yaru input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
YdZ start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n YF<=w2n bs ->
YDI sys ->
exists after launch launched child head before mark packet tx log buf dir floor msg fence first stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after /\Ya after(strlit "msg")msg /\
reached Yax after Ycq launch /\
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) /\YD launch child /\YjC launch child /\
YcR launch bs pl rows n bo arr tx log(builder buf)msg fence first /\
reached Ycq launch driver head /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(Ybk,before)=(None,mark) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
YaR head bs tx msg fence first owns /\
YfN head bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
(Ybx head msg /\Ybr head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)) /\
Yce head /\(forall ev,YD head ev ->Ybh head ev 16=0) /\
(forall ev,YD head ev ->Yj head ev 112=Word msg) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\Yj head msg 32=Word ptr) /\
(forall ev,YD head ev ->Ybf head ev msg) /\
(exists ready,reached Yax after prepared ready /\account_snapshot ready head bs tx /\YIH ready head tx /\(Yau ready ->Yau head)).
Proof.
intros D start Out Sys U P Time Run Prior Cell Cache Lo Sponge Miss.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
destruct(Yf72 input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Root U P Time Run Prior Cache Lo Sponge)
as(ready & child & rec & fee & Scope & (t & Call) & Fr & Gap & (Ev & Cur & _) & _).
pose proof(YaN _ _ _ _ Scope)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
assert(Cut:lower<=clock t)by lia.
destruct(Yi5Z input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t D Out Sys U P Time Run Prior Cell Scope Call)
as(after & before & last & packet & tx & log & buf & dir & floor & msg & fence & first & stop &
J & At & Msg & To & Seen & Output & Both & Geo & Room & Ext & G & Bnd & Zero & Link & Recipient & Links).
rewrite system_incorporate_shape in Both.
destruct(YaB Ybk Yon _ _ _ eq_refl Both)as(mark & Inc & Mark).
destruct(Ylt7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child
D Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut)
as(_ & _ & _ & _ & _ & _ & _ & _ & actual & Pa & Q).
destruct(YcH _ _ _ U P)as(Un & Pn).
set(owns:=Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(Yc2o input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn(Yn _ _ _ _ _ _ Root Scope)Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)
as(u & uend & head & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(actual=u)by exact(YY8 _ _ actual u _ _ Pa Pu);subst actual.
exists after,u,uend,child,head,before,mark,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
do 3(split;[assumption|]).
split;[exact(Yn _ _ _ _ _ _ To Visit)|].
do 3(split;[assumption|]).
split;[exact(YzY u bs tx msg fence first owns _(fun b len Own=>or_introl Own)Gu)|].
do 7(split;[assumption|]).
destruct(W Q)as(Tables & Catalog).
split;[exact Tables|split;[exact Catalog|]].
assert(V:reached body sys Ycq u)by exact(Yn _ _ _ _ _ _ Scope Visit).
split.
- pose proof Catalog as(_ & _ & _ & _ & (_ & Account & _) & _).
pose proof Gu as(h & os & fs & ws & Ptr & _ & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Cap:forall hp,Yo u hp ->w2n hp<=scratchStart).
{ intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;exact Hi. }
destruct(YaBB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after u uend head child tx log dir
_(Yd3F sys bo arr pl rows n bs cell Prior)D Out Sys U P Time Run Prior Cell At J
(Yn _ _ _ _ _ _ To Visit)Eval Ac Q Ts Site Cap Account)as(Reads & Warm).
split;[exact(Warm msg Msg)|].
exact(Yezd head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet
(w2n stop-w2n packet)Tables Catalog(or_intror(conj eq_refl eq_refl))Room
(YbfT head dir _ tx Reads)(Warm msg Msg)).
- pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(YeD4 input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell ready u u uend child head
D U P Out Sys Root Time Run Prior Cell Scope ltac:(lia)Pu eq_refl V Tc Ac Q Eval Site)
as(_ & Stack & _).
split;[exact Stack|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root V)as Launch.
pose proof(Yn _ _ _ _ _ _ Root Scope)as Ready.
pose proof(YN _ _(proj1 M)_ _ Ready)as Cr.
pose proof(Yfnr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child
D Out Sys U P Time Run Prior Cell Scope Ev)as Placed.
pose proof(YeD input ctxt s0 k _ _ ready(strlit "evm_empty")D Ready ltac:(cbn;auto))as Empty.
assert(St:Ya0 ready child rec)by exact(conj Ev(conj Cur(conj Empty Placed))).
pose proof(YdYd ready u child rec Cr Fr Gap St Pu)as Su.
pose proof(Ye9i ready u child rec Cr Fr Gap Cur Pu)as Z.
destruct(Yb2i input ctxt s0 k lower u uend child D Un Pn Launch Tc Ac Eval)
as(en & mid & r & h & final & ret & En & EnFrame & Body & H & HFrame & _ & _ & Older).
assert(h=head)by exact(YVj sys h head(YN _ _(proj1 M)_ _ Root)
(Yn _ _ _ _ _ _ V H)(Yn _ _ _ _ _ _ V Site));subst h.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Launch)En)as Me.
assert(Se:Ya0 en child rec)by(change(Ya0(Yl en)child rec);now rewrite EnFrame).
assert(Qe:YjC en child)by(change(YjC(Yl en)child);now rewrite EnFrame).
assert(A:YD head child).
{ change(YD(Yl head)child);rewrite HFrame;exact(proj1(Yb7v en mid child rec r Me Fr Gap Se Qe Body)). }
assert(Unique:forall ev,YD head ev ->ev=child).
{ intros ev Act;unfold YD in Act,A;rewrite A in Act;now injection Act. }
assert(HighWord:forall i,i=112 \/i=168 \/i=176 ->Yj head child i=Yj ready child i).
{ intros i Slot.
change(Yj(Yl head)child i=Yj ready child i);rewrite HFrame.
change(Yj mid child i=Yj ready child i);rewrite(YeVh i Slot en mid child rec r Me Fr Gap Se Qe Body).
change(Yj(Yl en)child i=Yj ready child i);rewrite EnFrame.
exact(Yg8O i Slot ready u child rec Cr Fr Gap Cur Pu). }
assert(LowWord:forall i,i<=168 ->Yj head msg i=Yj ready msg i).
{ intros i I.
destruct(YayC input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_ & Old).
pose proof Gu as(hp & os & fs & ws & _ & _ & Cap & _ & _ & _ & Size & Top & _).
change(w2n hp<=scratchStart)in Cap.
assert(B:w2n(msg+n2w i)%w<scratchStart).
{ rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Yj;rewrite(Older Q _ B);exact(Old _ B). }
split;[|split;[|split;[|split]]].
2:{ intros ev Act;rewrite(Unique ev Act),(HighWord 112(or_introl eq_refl));exact Link. }
2:{ destruct Recipient as(ptr & Low & High & Field).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite LowWord by lia;exact Field. }
2:{ intros ev Act;rewrite(Unique ev Act).
unfold Yj in HighWord,LowWord;unfold Ybf,Y8.
rewrite !HighWord by lia;rewrite !LowWord by lia;exact Links. }
2:{ exists ready;split;[exact To|].
pose proof G as(hp & os & fs & ws & Ptr & _ & Cap & _).
change(w2n hp<=scratchStart)in Cap.
destruct Se as(Act & Cont & Em & Place).
destruct(Yc3v en mid child rec r(cons(strlit "heap_ptr")nil)
ltac:(vm_compute;reflexivity)Me Em Act Cont Fr Gap Qe Body)as(Keys & _).
assert(Ph:Yo head hp).
{ change(Yo(Yl head)hp);rewrite HFrame.
change(Yo mid hp);unfold Yo;rewrite Keys by(cbn;auto).
change(Yo(Yl en)hp);rewrite EnFrame.
change(Yo u hp);unfold Yo;now rewrite Names. }
pose proof(Yn _ _ _ _ _ _ Visit Site)as R.
pose proof(YnF ready bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)G)as Gr.
pose proof(YnF head bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)Tables)as Gh.
split.
{ refine(Y3D ready head bs pl rows n bo arr tx log(builder buf)msg fence first owns(YAW ready bs tx msg fence first owns G)
(fun b len Own=>or_introl Own) (YbN _ _ _ _ R)(QNI.reached_byte_order _ _ _ _ R)_).
intros a L EndAddr _ _.
destruct(YayC input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
split.
{ intros b0 len x Low Size Fit Inside.
pose proof G as(h0 & _ & _ & _ & _ & _ & Limit & _ & TxRoom & FenceRoom & MsgRoom & HEnd & _).
change(w2n h0<=scratchStart)in Limit.
destruct(YayC input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_ & Old).
unfold YA in Inside;rewrite(Older Q x ltac:(lia));apply Old;lia. }
refine(Y3V ready head bs pl rows n bo arr tx log(builder buf)Gr Gh hp hp Ptr Ph(N.le_refl _)
(YbN _ _ _ _ R)(QNI.reached_byte_order _ _ _ _ R)_).
intros h a H0 L K;unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(YayC input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
intros ev Act;rewrite(Unique ev Act).
unfold Ybh;change(Yj head child 16)with(Yj(Yl head)child 16);rewrite HFrame.
change(Yj(Yl mid)child 16)with(Yj mid child 16);rewrite(YdOA en mid child rec r Me Fr Gap Se Qe Body).
change(Yj en child 16)with(Yj(Yl en)child 16);rewrite EnFrame.
change(Yj(Yl u)child 16)with(Yj u child 16);rewrite Z,Zero;reflexivity.
Qed.
End Qa1p.

Module QOa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc4 QcH QbR QxM Qew QT Qah Qb7 Qjj QLk Qan QQ Qai Qaf Qc1 QJ QeW Qlq Qb4L Qcl Qft Qaa QN QG Qaz Qrk Qad.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Example tail_ts:keeps_key(strlit "ts")Yar7 Yax=true.
Proof. vm_compute;reflexivity. Qed.
Local Example YcC8:keeps_key(strlit "bal_accounts")YgW body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

 
Lemma Yf7N {F}(s:state 64 F)bo arr pl rows n bs cell:
YbO s bo arr pl rows n bs cell ->
YhR s(fun owner _ _=>Yo s owner).
Proof.
intros Prior hp dir H Name.
destruct(YcoI s bo arr pl rows n bs cell Prior hp dir H Name)
as(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,zs;split;[exact D|].
split;[intros;exact H|split;[intros;exact H|]].
intros ad I k;exact(YCT s(YOb hp) (fun _ _=>Yo s hp)
ad _ _(fun _ _ _=>H) (Lists ad I k)).
Qed.

Theorem Yarw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax after ->reached Yax after Ycq launch ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
Yo sys tx.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail At Ts.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Out To))as C.
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yam _ _ Closed _ _ _ _(YN _ _ C _ _ Tail)tail_ts At))in Ts.
pose proof Prior as(_ & _ & _ & h & dir & _ & _ & _ & _ & _ & (_ & Account & _) & _).
assert(Name:FLOOKUP(globals after)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite(proj2(Yam _ _(proj1 accounts_key_preserved)_ _ _ _ C YcC8 Tail));exact Account. }
destruct(Yey6 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx dir
(fun owner _ _=>Yo sys owner)(Yf7N sys bo arr pl rows n bs cell Prior)
D Out To U P Cut Run Prior Cell Tail Ts Name)as(hp & ps & rs & zs & (_ & _ & _ & _ & Index & _) & Read & _).
destruct(Ydsg after hp dir ps rs Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
apply(Read dir 88);left;exists ks,ns,ord,pos,cap.
exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))).
Qed.

Lemma YIv(start sys:state 64 HostMemory.HostMemory)bs arr:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start body sys ->YdZ start sys bs arr ->
exists ws item,YaA sys ws item.
Proof.
intros M B Root(hp & ws & item & H & (Low & _) & Cache & _).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys)
by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Qc1.fresh_tx_site_heap start sys Qc1.fresh_tx_call M B eq_refl Fresh)
as(base & P & _ & Hi & Al).
unfold Yo in H;rewrite H in P;injection P as <-.
exists ws,item,hp;refine(conj H(conj Al(conj Hi(conj _ Cache)))).
exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low).
Qed.

 
End QOa.

Module QdIQ.
Import QuU.
Import QU Qld Qa3.
Import QaIw QC2 QbT1 QbHs Qnb Qsm QwM.
Import QT QbA QbF QdX.
Import Qae Qad QgR Qpf Qp2 Qau.
Import Q59 Qkh QtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QOF QzZ Qkh Qa9Q QaGf QbeQ Qa9P Qa1b QdA QY Qau Qgw Qia QZ Qdi Qa1 Qbj Qap Qf7 Qcc Qaj Qc6 QbE Qa5 QQ QaQ QbS Qab Qxg Qai Qcf QJ QqV Qmz Qbiz QaTY QGU QjA QqG Qaa QN QG Qjp Qad QnQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QyD.
Import QyB.
Import Qxm Qa3 Qjq QmL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QdA QY Qep Qgw Qcz Qjy Qdu Qdi Qa1 Qbj Qap Qf7 Qcc QaE QaL Qc6 QaV QaZ QbE Qa5 QaQ Qcy Qxg Qai Qcf QJ Qac QqV Qmz QaUK Qaa5 QafS QGU Qaa QN QG QIK Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.


Import QXP QiV QDF Qdd Qcf QiR Qxm QGv Qarw QPy Qya QoJ QlI Qky QZ Qc6 Qcy QcK QLE Qb8 QdX QwM Qbh Qcz QbQ QQ QG.
Local Opaque evaluate Yi.
 
Lemma Ylyl input ctxt s0 k cut head(x y:state 64 HostMemory.HostMemory)j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
Yvc start cut ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->YbM(dec_clock x)y j ->cut+1<=clock y ->
YbL start x ->
exists mid ep en child rec parent prev rv z,
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) /\
evaluate(Qep.epilogue_call,mid)=(None,ep) /\
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en /\
evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z /\
YDX en child rec parent prev /\Yj en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yj mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Res H Pre On Run Ony Step Low Bx.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
set(lower:=cut+1)in *.
destruct Bx as(child & rec & tail & root & stack & Ex & N & Ch & L & Pk & PB & fp & Fm & Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Ycc x)by exact(Yn _ _ _ _ _ _ H(Ycf head x Pre)).
destruct(YeF x On)as(w & G & Pos & Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Yoc y)by(destruct(YeF y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(YaqA(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & Out).
assert(Ven:reached QG.entry_call start Qcz.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
destruct(YYR input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
pose proof Ex as((Act0 & Cur0 & _ & _) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi1 & SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YD in *;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YWs start en rec(proj1 M)Ven CurEn)as(kd & G16 & Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_ & FrH & _).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)
by(apply Hi;rewrite Yq by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as <-;reflexivity. }
destruct(Yal7 x child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & Ord & Ev & Cr & Mr & R8 & G0 & Fc & Fp & Gap & Gp & Sc & PlP & B & S & C & Rm & Lim & Stop & End & PBp & Fpl & Rlo' & Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->Ypb en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYR input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YcDM input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YD;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->
forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYR input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YcDL input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YD;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:YdS(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_ & _ & _ & (b9 & sp9 & c9 & fp9 & top9 & _ & _ & _ & _ & _ & _ & _ & T9 & F9 & _ & Fo9 & _)) & (bb9 & cc9 & top8 & _ & _ & T8 & Le8 & _) & _).
rewrite T9 in T8;injection T8 as <-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yq by lia;lia]]. }
assert(R216:Yj x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16 /\Yj mid parent 232=Yj en parent 232 /\Yj mid parent 8=Yj en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYR input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YdcG input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YD;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(YaC1(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yj;rewrite(Yaso(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybo x parent 144)as R144.

assert(Shared:forall r z,evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
YDX en child rec parent prev /\YaVq en).
{ intros r z FRun Fl Lz.
destruct(CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz)as(Mg & CMg & IC).
exact(
let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=YdcH input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(Yb9F en child rec parent prev EF Cr2)). }
destruct Out as[(rv & z & FRun & Fz & Cz)|(exn & z & Raised & _ & Ck)].
- exists mid,ep,en,child,rec,parent,prev,rv,z.
refine(conj Sel(conj Epi(conj Edge(conj FRun(conj Fz(conj(proj1(Shared _ _ FRun Logic.I ltac:(lia)))_)))))).
assert(Zero:Yj en parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite(Yaso(dec_clock x)en parent rec Hi Fp Rlo Rhi 216 ltac:(lia));exact R216. }
split;[exact Zero|];intros sn last Sn Fs Chd Last.
assert(ActEn:YD en child)by(unfold YD;rewrite(Keys(strlit "ev"))by(cbn;tauto);exact Ev).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Chd;exact ActEn).
assert(Addr:w2n(parent+n2w 216)%w=w2n parent+216)by exact(QwM.frame_offset parent 216 Fp ltac:(lia)).
pose proof(f_equal(@memory _ _)Fs)as Mem;change(memory sn=memory en)in Mem.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Create|Other].
+ assert(Llast:lower<=clock last)by(pose proof(YaWY _ _ _ _ Sn _ _ _ _ FRun Last);lia).
destruct(Yafz input ctxt s0 k lower en sn last child rec D Layout Ven ActEn CurEn Rlo Fc
(Yac _ _ _ _ Sn)Fs Child Create Last Llast)as(_ & Keep & _).
unfold Yj;rewrite(Keep(parent+n2w 216)%w ltac:(lia)ltac:(right;lia)),Mem;exact Zero.
+ rewrite(YawZ sn last Other Last);unfold Yj;rewrite Mem;exact Zero.
- exfalso;exact(YcQv en z exn(path_mapped _ _ _ _ M Ven)
(proj2(Shared _ _ Raised eq_refl ltac:(lia)))Raised).
Qed.
End QdIQ.

Module QbUj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdA Qkc Qb8 Qet QjL QiS Qcw Qh8 Qep Qdu Qag QbG6.

Lemma Yfs7 {F}(start pre x:state 64 F):
Yl x=Yl pre ->clock x<=clock pre ->
YbL start pre ->YbL start x.
Proof.
intros Same Time(ev & rec & tail & root & stack & Ex & Nested & Chain & Launch & Banks & Buf & fp & Ptr & Saved).
assert(M:memory x=memory pre)by exact(f_equal(@memory 64 F)Same).
assert(G:globals x=globals pre)by exact(f_equal(@globals 64 F)Same).
assert(MG:Yx x=Yx pre)by(unfold Yx;now rewrite M,G).
exists ev,rec,tail,root,stack;refine(conj(Yei pre x ev rec MG Ex)(conj Nested(conj _(conj _(conj _(conj(Yej pre x ev MG Buf)_)))))).
- refine(YaEM pre x ev rec _(fun _=>True)Chain _ _);[intros f I i K;exact Logic.I|intros;now rewrite M].
- refine(Yd2G start pre x root rec stack Launch Time _);unfold YdCX;rewrite M;auto.
- now rewrite M.
- exists fp;now rewrite G,M.
Qed.

 
Lemma Yhw1 {F}(start head pre x:state 64 F) (L:state 64 F->Prop)lower:
live_history L head pre ->Yal Yap pre=true ->lower+1<=clock pre ->
(forall u,live_history L head u ->Yal Yap u=true ->lower+1<=clock u ->YbL start u) ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yl x=Yl pre ->YbL start x.
Proof.
intros Hist On Cut Heads Past Active Same.
destruct(N.le_ge_cases(clock x)(clock pre))as[Late|Early].
- exact(Yfs7 start pre x Same Late(Heads pre Hist On Cut)).
- assert(Trace:forall u,live_history L head u ->layout_trace head(live_history L head)u).
{ intros u H;induction H;[constructor|eapply layout_next;eassumption]. }
exact(Heads x(Yd2m head _ pre x(Trace pre Hist)Past Hist Early)Active ltac:(lia)).
Qed.

Lemma YfC4 {F}(x a ep b:state 64 F):
Yal Yap x=true ->0<clock b ->
evaluate(Ygf,Ya2(dec_clock x))=(None,a) ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
evaluate(YfB,ep)=(None,b) ->
Yal Yap(YcP(dec_clock x)b(strlit "done"))=true.
Proof.
intros On Time Sel Epi Arm.
pose proof(YeV(strlit "go") (Ygf,Ya2(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeV(strlit "go") (Qep.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeV(strlit "go") (YfB,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcP(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcP;cbn[set_locals locals];rewrite Ya8p;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(YgK(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
unfold Yal in *;rewrite Guard;destruct(eval x Yap)as[[[w]| | ]|];try discriminate.
apply Bool.andb_true_iff in On as(T & _);apply Bool.andb_true_iff;split;[exact T|].
apply Bool.negb_true_iff,N.eqb_neq;change(clock b<>0);lia.
Qed.
End QbUj.

Module Qcme.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdA QiS QnF QbUj QbG6 Qdu Qh8 Qep Qhq Q59 QG Qaa.
Import SourceSemantics Parameters.

Lemma YhwX start(head mid ep b:state 64 HostMemory.HostMemory)L lower:
mapped head ->reached QG.entry_call start driver head ->Yvc start lower ->
reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->lower+1<=clock b ->
Ydx L head mid lower ->
(forall u,live_history L head u ->Yal Yap u=true ->lower+1<=clock u ->YbL start u) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->evaluate(YfB,ep)=(None,b) ->
exists x z j,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,z) /\Yal Yap z=true /\
clock z=clock b /\Yl b=Yl z /\YbM(dec_clock x)z j /\
Yl mid=Yl x /\evaluate(Ygf,Ya2(dec_clock x))=(None,mid) /\
YbL start x /\YbNt x.
Proof.
intros M Root Clean Hit Done Run Time(pre & Prev & OnPre & Cut & Same & Hist)Heads Epi Arm.
destruct(Yc3N head mid(proj1 M)Hit)as(x & Past & On & Sel).
set(z:=YcP(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YU,dec_clock x)=(None,z)).
{ unfold z.
change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(Ygf,?st)]=>change(evaluate(Ygf,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
destruct(YaQ YI YU(dec_clock x))as(j & W).

pose proof(YetN(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Ycf head x Past)))Step W Sel Done)as Work.
pose proof Work as(mid' & u & n & Sel' & _ & Frame & _).
rewrite Sel in Sel';injection Sel' as <-.
change(Yl mid=Yl x)in Frame.
pose proof(Yhw1 start head pre x L lower Hist OnPre Cut Heads Past On(eq_trans(eq_sym Frame)Same))as Bank.
assert(Next:Yal Yap z=true)by exact(YfC4 x mid ep b On ltac:(lia)Sel Epi Arm).
pose proof(proj1(Clean head x z j Root Past On Step Next Work Time Bank))as Saved.
exists x,z,j;exact(conj Past(conj On(conj Step(conj Next(conj eq_refl(conj eq_refl
(conj Work(conj Frame(conj Sel(conj Bank Saved)))))))))).
Qed.
End Qcme.

Module Qcw3.
Import QT QbA QbF QdX.
Import Qae Qad QgR Qpf Qp2 Qau.
Import Q59 Qkh QtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QOF QzZ Qkh Qa9Q QaGf QbeQ Qa9P Qa1b QdA QY Qau Qgw Qia QZ Qdi Qa1 Qbj Qap Qf7 Qcc Qaj Qc6 QbE Qa5 QQ QaQ QbS Qab Qxg Qai Qcf QJ QqV Qmz Qbiz QaTY QGU QjA QqG Qaa QN QG Qjp Qad QnQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QyD.
Import QyB.
Import Qxm Qa3 Qjq QmL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QdA QY Qep Qgw Qcz Qjy Qdu Qdi Qa1 Qbj Qap Qf7 Qcc QaE QaL Qc6 QaV QaZ QbE Qa5 QaQ Qcy Qxg Qai Qcf QJ Qac QqV Qmz QaUK Qaa5 QafS QGU Qaa QN QG QIK Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.


Import QXP QiV QDF Qdd Qcf QiR Qxm QGv Qarw QPy Qya QoJ QlI Qky QZ Qc6 Qcy QcK QLE Qb8 QdX QwM Qbh Qcz QbQ QQ QG.
Local Opaque evaluate Yi.
 
End Qcw3.

Module QaXe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdA QiS QnF QbUj QbG6 Qdu Qh8 Qep Qhq Q59 QG Qaa.
Import SourceSemantics Parameters.


Import QKt Qjy Qcz Qb8 Qp2 QcO Qcf QaE Qya Qai Qcme.

Lemma YlFM {F}(s t u:state 64 F):
child_run YGZ s Qcz.finish_body t ->
child_run YGZ s Qcz.finish_body u ->t=u.
Proof.
intros A B;inversion A;subst;inversion B;subst;
match goal with
|H:QJ.entry_call s ?f ?args _ ?ls _,K:QJ.entry_call s ?f ?args _ ?ls' _ |- _ =>
destruct(YdtK s f args _ _ _ _ _ _ H K)as(_ & Eq & _);congruence
end.
Qed.

Lemma Yeb3 {F}(start y z:state 64 F):
YbL start y ->Yl y=Yl z ->Yce z.
Proof.
intros(ev & rec & tail & root & stack & (Start & _ & e & r & A & C & Fr & Lo & Hi & _) & _)Same.
pose proof Start as(A' & C' & _).
unfold YD in A,A';rewrite A in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;refine(conj Fr(conj Lo(conj Hi _))).
change(Ya0(Yl z)e r);rewrite <-Same;exact Start.
Qed.
End QaXe.

Module QcMU.
Import QaIw QC2 QbT1 QbHs Qnb Qsm QwM.
Import QdIQ Qjq Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QdA QiS QnF QbUj QbG6 Qdu Qh8 Qep Qhq Q59 QG Qaa.
Import SourceSemantics Parameters.


Import QKt Qjy Qcz Qb8 Qp2 QcO Qcf QaE Qya Qai Qcme.


Import Qcw3 QaXe QY QaV.
Lemma YhhW input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
Yvc start cut ->mapped head ->reached QG.entry_call start driver head ->
reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->cut+1<=clock b ->
Ydx L head mid cut ->
(forall u,live_history L head u ->Yal Yap u=true ->cut+1<=clock u ->YbL start u) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->evaluate(YfB,ep)=(None,b) ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->
Yce z /\exists child rec parent prev,
YDX en child rec parent prev /\Yj en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yj mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body.
destruct(YhwX start head mid ep b L cut M Root Clean Hit Done Run Time Origin Heads Epi Arm)
as(x & y & j & Past & On & Iter & Next & Tick & Same & Work & Frame & Sel & Bank & Saved).
assert(Low:cut+1<=clock y)by lia.
destruct(Ylyl input ctxt s0 k cut head x y j D Layout U P Clean Root Past On Iter Next Work Low Bank)
as(mid' & ep' & en' & child & rec & parent & prev & rv & z' & Sel' & Epi' & Edge' & Ret & Exit & Facts).
rewrite Sel in Sel';injection Sel' as <-.
rewrite Epi in Epi';injection Epi' as <-.
pose proof(YlFM _ _ _ Edge Edge')as Eq;subst en'.
rewrite Body in Ret;injection Ret as _ <-.
split;[|exists child,rec,parent,prev;exact Facts].
destruct(YaQ YI YU(dec_clock x))as(cost & W).
pose proof(YetN(dec_clock x)y mid cost(proj1(path_mapped _ _ _ _ M(Ycf head x Past)))Iter W Sel Done)as CleanStep.
exact(Yeb3 start y z
(Yd13 input ctxt s0 k cut D Layout U P Clean head x y cost Root Past On Iter Next Low Bank W CleanStep)Exit).
Qed.
End QcMU.

Module QdIR.
Import QcMU QbZl Qnb.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Lemma Ylyj lower fin child rec parent prev:
YDX fin child rec parent prev ->Yj fin parent 216=panSem.Word(n2w 0) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yj mid parent 216=panSem.Word(n2w 0)) ->
YetK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower ->YeFq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower.
Proof.
intros Facts Zero Room Rows.
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Reg.
destruct(Yy4 f)eqn:Kind;try exact Logic.I.
- apply YehY in Kind;subst f;intros ev Active.
destruct(YetI fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero)H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)
H34 H35 Lex Here)as(Parent & _ & Write).
unfold YD in Parent,Active;rewrite Parent in Active;injection Active as <-;exact Write.
- apply YehX in Kind;subst f.
exact(Ydvh x z args body ls rt r(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))Enter Eval End
(YdUy fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- intros Choice ev Active;destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+ apply bool_decide_spec in Ret;subst f;intro Nonliteral;left.
refine(YeLL fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R))_ H34 Lex Here Active Nonliteral).
exact Room.
+ refine(Rows site f args x body ls rt r z _ Lex Here Enter Eval End Cut Reg ev Active).
unfold YaCa in Choice;rewrite Ret in Choice;cbn in Choice.
apply orb_true_iff in Choice as[T|T];apply bool_decide_spec in T;auto.
Qed.
End Driver.
End QdIR.

Module Qa19.
Import QcMU QbZl Qnb.
Import QdIR.
Import Qoc QaW.
Import Qcx.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.

Import QbZl QLA Qhq Qw2 Qbj QbE.
Lemma actual_child_path {F}(mid ep:state 64 F):
Ya mid(strlit "done")(n2w 1) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv mid YfB ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached Ybv mid YG5 mid).
{ change(reached(If Yy9 YG5 panLang.Skip)mid YG5 mid).
eapply reached_child;[apply reached_root|exact(branch_run Yy9 YG5 panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybv mid(Seq Qep.epilogue_call YXe)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached Ybv mid YXe ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run Yky YoH YfB ep(n2w 0)Kind).
Qed.
Section Driver.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.


Let L:=fun s=>G s /\Yce s.
Definition finish_rows_inputs(start s ep:state 64 HostMemory.HostMemory)lower :=
forall pre,live_history L s pre ->Yal Yap pre=true ->lower+1<=clock pre ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->Yl en=Yl ep ->
YjD pre en ->mapped en ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->G en ->
forall child rec parent prev,YDX en child rec parent prev ->
Yj en parent 216=panSem.Word(n2w 0) ->
YetK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.

Lemma Ya0S input ctxt s0 k lower head a ep b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(lower+1) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yvc start lower ->mapped head ->reached QG.entry_call start driver head ->
reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower+1<=clock b ->
Ydx L head a lower ->
(forall u,live_history L head u ->Yal Yap u=true ->lower+1<=clock u ->YgT start head bs pl rows n bo arr tx log buf msg fence first L u) ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->
finish_rows_inputs start head ep lower ->
Ygin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Kind Arm Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow Low Ge.
destruct(YcH _ _ _ U P)as(Up & Sp).
destruct(YhhW input ctxt s0 k lower head a ep b en z r L D Layout Up Sp Clean M Root Hit Done Run Time Origin
(fun u H O T=>proj1(proj1(Heads u H O T)))Epi Arm Edge Body)as(Stack & child & rec & parent & prev & Facts & Zero & Room).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Hit
(Yn _ _ _ _ _ _(actual_child_path a ep Done Epi Kind)Here)))as Visit.
assert(End:lower+1<=clock z).
{ pose proof(YaN _ _ _ _ Here)as T;rewrite Arm,Body in T;cbn[snd]in T;lia. }
split;[|exact Stack].
exact(Ylyj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
lower en child rec parent prev Facts Zero Room
(Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow End Ge child rec parent prev Facts Zero)).
Qed.
End Driver.
End Qa19.

Module QRj.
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
Import Qc4 QcH QbM QdJ Qjj QbW Qac QjG QN Qaq Qar Qad Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU QcX.


Import Qnw Qlq Qmr QlH Qva Qgp.

Import QLR Qrh QmA QDz Qxe.

Import Qn2 QHk QQ.

 
Import Qbx.

Lemma Yap0 {F}(s t:state 64 F)dir bound hp top parts records zones ix:
YdE s dir bound ->
YcF s hp dir parts records zones ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->mapped s ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall c l,Yea s hp dir parts records zones c l \/YV ix c l ->
forall a,YA c l a ->memory t a=memory s a) ->
YdE t dir bound.
Proof.
intros(h & ps & rs & zs & Old & Read & Idx & Lists)D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
set(req:=Ysr s hp dir).
pose proof(YJX _ _ _ _ _ _ Old)as Mini.
assert(Seen:YpX s dir(w2n hp)ps req zs ix).
{ exists hp;refine(conj Mini(conj _(conj Name Ready)));split.
- intros c l J;exact(proj2(proj2(YmL _ _ _ _ _ _ Mini c l J))).
- intros r N R c l J;exact(proj2(Yc1 s hp r c l R J)). }
assert(W:forall c l,Yea s hp dir ps req zs c l ->
forall a,YA c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l(or_introl(YFP _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(YM6 s t dir _ ps req zs ix hp top Seen M(proj1 D)Ptr Grow Dom Byte A I
ltac:(intros c l[J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop & New & _ & _ & After).
exists stop,ps,req,zs;split;[exact New|].
refine(Yaqr s t hp stop dir ps ps req zs bound ix Mini _ W Name I Ready After).
split;[|split;[exact Idx|]].
- intros c l J;exact(Read c l(YFP _ _ _ _ _ _ _ _ _ _ Old J)).
- intros ad J;exact(Lists ad(J _ _ _ Old)).
Qed.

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
Import QcH QaIu Qlb Qax Qa1 Qbj Qcu QbO Qct Qc6 QbE Qa5 QaQ QfC Qf1 Qao QJ Qbe1 Qo7 QaS Qft Qaa QN.
Import Qab Qew Qah QbM Qcy Qgp QiS QdJ Qad Qaq QQ Qac Qae Qul Qaf QjG QlH Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")YgW)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")YgW YU=true /\
forallb(entry_ok(Yae false)YgW)(functions guestAst)=true /\
keeps_key(Yae false)YgW YU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qus QmO Q7N Qlq Qmr Qva Qc4.

Lemma YY3 {F}(s t:state 64 F)dir bound:
Yl t=Yl s ->YdE s dir bound ->
YdE t dir bound.
Proof.
intros Frame(hp & ps & rs & zs & D & Keep).
exists hp,ps,rs,zs;split;[exact(Yty s t hp dir ps rs zs Frame D)|].
change(Ybco(Yl t)hp dir ps rs zs bound).
rewrite Frame;exact Keep.
Qed.

Lemma Yae6 {F}(s:state 64 F)dir bound tx:
YdE s dir(YcO bound tx) ->
YdE s dir bound.
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists).
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros p k J;exact(proj2(Read p k J)).
- intros ix N R p k J;exact(proj2(Idx ix N R p k J)).
- intros ad J k;exact(YCT s _ _ ad _ _(fun p l(Q:YcO bound tx p l)=>proj2 Q) (Lists ad J k)).
Qed.

 
Theorem YbCf {F}(Live:state 64 F->Prop)(s:state 64 F)dir bound ceiling lower lo owns:
mapped s ->YeO dir lo ceiling owns s ->
YaBC Live s dir ceiling lower lo owns ->
YdE s dir bound ->
forall x,live_history Live s x ->Yal Yap x=true ->lower<clock x ->
YdE x dir bound.
Proof.
intros M Seed Writes Start x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(YY3 s(YcY s)dir bound eq_refl Start).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Early:lower<clock a)by lia.
pose proof(YAe Live s dir ceiling lower lo owns M Seed Writes a P On Early)as Cover.
destruct(Writes a b Prefix P On Run Again Time La(Lb Again)Cover)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _ & Name & Ready) & Keep).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold Yo in T,H;rewrite H in T;now injection T).
subst h.
pose proof(path_mapped _ _ _ _ M(Ycf s a Prefix))as Ma.
destruct(Ydzs a b hp(proj1 Ma)H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct directory_checks as(C & K & I & J).
exact(Yap0 a b dir bound hp top parts records zones index(IH On Early)Dir Name Ready Ma Pt Grow D B
(Yao _ _ C(YU,dec_clock a)(proj1 Ma)K _ _ Run)
(Yao _ _ I(YU,dec_clock a)(proj1 Ma)J _ _ Run)Keep).
Qed.
End QRj.

Module QbPV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QaG QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qj8 QaD QrK.
Import QalQ QuV QaR Qbm QaNl.

Import QaA QasL QlT Qi0 Qas Qr3 Qaoq.

 
Lemma YeJv {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:
YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Ybtq x log fence(w2n first-w2n fence).
Proof.
intros Live.
pose proof Live as(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof Lay as(H & Al & Lim & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
refine(YaSg x bs pl rows n bo arr tx log address builder msg fence first prior
(YR bs pl rows n bo arr tx log builder fence first)fence(w2n first-w2n fence)
(fun _=>False)Live(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))
(or_intror(conj eq_refl eq_refl))_ ltac:(intros;contradiction)ltac:(intros;contradiction)).
intros rn i h r Name Lt T Ptr Ready No c k Seg.
rewrite N in Name;injection Name as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & E).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(R & Apart).
assert(q=r)by exact(Ya6 x hp h q r R Ready E).
subst q;exact(Apart fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.

Lemma Yf7S {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
YHF x y log ->Ybx x msg ->Ybx y msg.
Proof.
intros(_ & _ & _ & addr & lo & prior & Low & State & Floor & Gap)Pass Warm.
pose proof(YeJv x bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior State)as Group.
destruct State as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds) & _).
pose proof(proj1(Bounds fence(w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))))as Base.
assert(Below:forall q,Yo x q ->w2n fence+(w2n first-w2n fence)<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as <-;lia. }
refine(YqU x y msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p I;apply(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)Base ltac:(lia)Below Group)).
unfold YA in *;lia.
Qed.
End QbPV.

Module QaWk.
Import Qlq Q7N.
Import Qeu.
Import Qa1n QqQ.
Import Q4F.
Import QdM QbDY.
Import QuV.
Import Qye QHk.
Import Qta.
Import QqZ.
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
Import QaA QgD QcH QalQ Qf3 Qb9 Qpa QaRe Qas QdI QQO Qv2 Qbj Qaj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab QJ Qac QgK Qabi QiS Qje QbZj Qi0 QbUb QqQ QN QG Qad QcC.
Import Q8z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbPV QbKU QnF Q4P Qyo QlT QZ Qaq Qa1 Qaf Qaa Qay.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YaU4(head:S)msg high:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
high+1<clock y ->Ybx x msg ->Ybx y msg.

Lemma YlKh(head:S)msg high:
YaU4 head msg high ->Ybx head msg ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
high+1<clock x ->Ybx x msg.
Proof.
intros Step Warm x Prefix;induction Prefix as[|a b P IH On E];intros Next Cut.
- exact Warm.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock b<=clock a-1)in Bound.
exact(Step a b P On E Next Cut(IH On ltac:(lia))).
Qed.

Lemma Ybz6(head last:S)ret high bs pl rows n bo arr tx log buf msg fence first floor(Live:S->Prop):
mapped head ->YbH bs tx log bo arr floor ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->high+1<=clock last ->
YaU4 head msg high ->Ybx head msg ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->high<=clock x ->
live_history Live head x /\Yau x) ->
(forall a,Ydx Live head a high ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
Ybx last msg.
Proof.
intros M Geo Run Cut Steps Warm Ready Storage.
destruct(YbRE head last ret(proj1 M)Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Hist & Links).
assert(Age:high+1<=clock x)by lia.
destruct(Storage x(ex_intro _ x(conj Pr(conj On(conj Age(conj eq_refl Hist))))))as(frames & Store).
pose proof(path_mapped _ _ _ _ M(Ycf head x Pr))as Mx.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Frame).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x mid frames Frame Store)as St.
destruct(Ycx7 mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mid Geo(Yb8 x mid Frame Links)St Epi)as(_ & _ & _ & _ & Groups & _).
assert(W:Ybx mid msg).
{ change(Ybx(Yl mid)msg);rewrite Frame;exact(YlKh head msg high Steps Warm x Pr On ltac:(lia)). }
pose proof(Yf7S mid ep bs pl rows n bo arr tx log buf msg fence first frames St Groups W)as Order.
unfold Ybx;rewrite(f_equal(@memory _ _)End:memory last=memory fin),(YMG ep fin Root);exact Order.
Qed.

Lemma YbiJ(last tailfin before:S)bs pl rows n bo arr tx log buf msg fence first packet stop:
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yl tailfin=Yl last ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ybx last msg ->Ybx before msg.
Proof.
intros(_ & _ & _ & Write & _)End Room Size Warm.
refine(YqU tailfin before msg ltac:(pose proof(w2n_lt stop);lia)_ _).
- intros a H;apply Write;intros i Small E;subst a;unfold YA in H.
rewrite Yq in H by(pose proof(w2n_lt stop);lia);lia.
- change(Ybx(Yl tailfin)msg);now rewrite End.
Qed.
End QaWk.

Module Qa1q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import QnF Qc6.
Import Qgp Qus QdJ QlH Qaq Qa4 QhX QjG Qc4 Qd2 Qar QbM.
Import QmO.
Import QAa QaHa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import HostMemory.
Import QaWk QbPV Q4P QbKU Qi0 QdI QlT QQO QqQ Qep Qas Qbp9 Qh8 QiR QyC.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.



Definition YYV(s:state 64 F)lower:=
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->Ydx L s a(lower+1) ->
L a ->L b ->forall frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames ->
forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv a YfB ep ->
evaluate(YfB,ep)=(None,b) ->
Ybx ep msg ->Ybx b msg.

Definition YfhW(s:state 64 F)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->
Ybx a msg ->Ybx b msg.

Theorem Ybq0(s:state 64 F)high:
let lower:=high+1 in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
YYj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high ->
YbH bs tx log bo arr floor ->
(forall a,Ydx L s a high ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
YYV s lower ->YfhW s lower ->
YaU4 s msg high.
Proof.
intros lower M Own Room Init Sites Geo Storage Child Other pre y Prefix On0 Iter On Cut Warm.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
pose proof(Yag1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high M Own Room Init Sites)as Heads.
destruct(Heads pre Prefix On0 ltac:(lia))as(History & Old).
destruct(Heads y(prefix_next s pre y Prefix On0 Iter)On ltac:(lia))as(_ & Next).
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R & W);split;[exact(YfV x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeF _ On0)as(w0 & Guard0 & NZ & Pos0).

assert(Above:lower+1+1<=clock pre)by(unfold lower;lia).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Ycf s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YaOu driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ assert(Origin:Ydx L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).

assert(Orig:Ydx L s mid high)by(exists pre;refine(conj Prefix(conj On0(conj _(conj Frame History))));lia).
destruct(Storage mid Orig)as(frames & Head).
pose proof(Lf pre mid Frame Old)as LM.
assert(Wmid:Ybx mid msg)by(change(Ybx(Yl mid)msg);now rewrite Frame).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(YafT mid fin Done End)as(ep & _ & Epi & Exit).
destruct(Ycx7 mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mm Geo(proj2(proj1 LM))Head Epi)as(_ & _ & _ & _ & Groups & _).
pose proof(Yf7S mid ep bs pl rows n bo arr tx log buf msg fence first frames Head Groups Wmid)as Wep.
change(Ybx fin msg).
destruct Exit as[(_ & Root)|(Kind & Path & Arm)].
* unfold Ybx;rewrite(YMG _ _ Root);exact Wep.
* exact(Child mid fin Site Done End Cut Origin LM(Lf(YcP(dec_clock pre)fin(strlit "done"))fin eq_refl Next)
frames Head ep Epi Kind Path Arm Wep).
+ set(a:=Ybj(Ya2(dec_clock pre))pc)in *.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Origin:Ydx L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
change(Ybx out msg).
destruct(classic(Yer a op))as[Test|No].
* pose proof La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _ & _ & _ & Msg & Bound & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YEK a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).

apply(YqU a out msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros p[_ Hi];apply W;lia.
* assert(Edge0:Ywf L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Yjq(dec_clock pre)out pc)out eq_refl Next)Warm).
Qed.
End Driver.
End Qa1q.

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
Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Import QnF Qc6.
Import Qgp Qus QdJ QlH Qaq Qa4 QhX QjG Qc4 Qd2 Qar QbM.
Import SourceSemantics.
Import HostMemory.
Import Qaly Qbx QdU QdI QQB QaYQ Qa6Z QjJ QG Qih.
Import Qf8 Qht Qah Qba Qawa QGB Qaz Qby Qahp QeY.
Import QmO.
Import QAa QaHa.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.


Import HostMemory.
Import Qaly Qbx QdU QdI QQB QaYQ Qa6Z QjJ QG Qih.
Import Qamz Qbxx Qj2 Qho QdA Qp8 BBCopy QmK QjU Qai Qan QaE Qaj QjI.
Import Qgj QaG5 QaLr QaEH QY QaxW QZ Qcc Qxg QtY QGU Qb8 Qau QbS QbQ Qaw QcL QeJ Qavd.
Import QmO.
Import QAa QaHa.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import Qa1q QlT QauL.
Section Regions.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Definition YeMZ(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfi -> ~List.In(w2n op)YmA ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->Ybx b msg.

Definition YguU(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->YGH(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->Ybx b msg.

Theorem YjTl input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n YF<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YjL head lower L ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
YeMZ head lower ->
YguU head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads Write.
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yfi))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)YmA))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & _) &
((_ & Full) & Floors & _) & _).
assert(Chain:YaK pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l & Inv) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Logs:YK4(Yl a)ev rec l)by(rewrite Eq;exact(Yazm pre ev rec tail l Fr Inv)).
pose proof(YdKy pre a ev msg _(f_equal(@memory 64 _)Eq)
(Floors ev rec tail Chain ev rec(or_introl eq_refl)) (proj2(proj1 Logs)))as After.
pose proof(proj1(YFs start a pre(proj1 M)Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(YlZ start pre Ycc lower M(Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Root(Ycf head pre Prefix))ltac:(lia))as A.
assert(Arena:Y7 a)by(change(Y7(Yl a));now rewrite Eq).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YFi a ev l hp(fun x=>w2n x+8<=w2n msg+176)).
{ change(YK4 a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n0 & cap & Slot & Vec & Min & High & Pos & Fit & End & _) & _ & Addr).
rewrite Addr in Slot;injection Slot as <-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(YbSp start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_ & _ & _ & W & _).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[_ Hi];exact(W x Hi). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Yl4 a(w2n op)).
{ unfold Yl4.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YFs start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _) & _) & _) & Stack).
destruct(Ya7f input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_ & _ & W).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia.
Qed.
Theorem YjTj input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->
Yho start pl ->w2n pl<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
YguU s lower ->YfhW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl & End & Gap & Arr & Floor)Writers.
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg & _) & _) & Stack).
destruct Reg as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & LimitHp & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(classic(YjQ op))as[Ar|Ar].
{ destruct(YazI input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_ & _ & _ & _ & W).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
destruct(Yauy start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)
as(_ & _ & W).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(Yabd a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YJf input ctxt s0 k a D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_ & _ & W).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[unfold YRg;lia|lia].
Qed.
End Regions.
End Qb5h.

Module QbUk.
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
Import Qale QZs Qalx QayV.


Import QaHa.
Import QY Qan Qalf QaSK.
Import Qgj QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB Qai QcO Qsl Qcf QJ Qac Qag QaOO Qgp QmO Qajx QnF QjU QiS Qmz QcU Qic Qaa QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj QfR.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import Qb5h QlT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Regions.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Definition YguY(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfi -> ~List.In(w2n op)YmA ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->w2n op<>93 ->Ybx b msg.

Theorem history_tstore_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
YguY head lower ->
YeMZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start Sub Root Key(Bl & End & Gap & Arr & Floor)Heads Sites.
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & _) & _) & _ & _ & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _ & _ & _ & _ & _ & _ & J & Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi].
assert(Mode:journal_word a bs tx log msg fence first x).
{ exists owns,fence,(w2n first-w2n fence).
split;[exact R|split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|split;[right;split;[lia|left;lia]|]]].
unfold YA;lia. }
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
Definition YguW(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfi -> ~List.In(w2n op)YmA ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\0<Ybh a ev 16) ->
Yx a<>Yx s ->Ybx b msg.

Theorem history_self_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
w2n YF<=w2n bs ->YiM head msg owns ->
(forall ev,YD head ev ->Ybh head ev 16=0) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
YguW head lower ->
YguY head lower.
Proof.
intros D start U P Sub Root Key(Bl & End & Gap & Arr & Floor)Sponge Query EmptyHead Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\0<Ybh a ev 16).
{ intros ev Active;destruct(YbAE a op ev No Active)as(Enough & Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybh a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_ & ev & rec & Fr & Small & Space & St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YD head ev)by(unfold YD;now rewrite <-Gl).
specialize(EmptyHead ev EvH);unfold Ybh,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) & _ & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _).
pose proof(Yu5 a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Missing].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(YtT head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yy)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\YA c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YA;lia]. }
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P(Yn _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix
(YfS bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exact Watch.
Qed.
Definition YguV(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfi -> ~List.In(w2n op)YmA ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\0<Ybh a ev 16) ->
Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->Ybx b msg.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->

(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=Yi ->YjL head lower L ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
YguV head lower ->YguW head lower.
Proof.
intros D start U P Root Key(_ & JL & BO & Arr & _)Sub CodeStart Fuel Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60)))as[Kind|Else].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yk0 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->YdU a).
{ intro Code;exact(proj1(YFs start a pre CodeStart
(Yn _ _ _ _ _ _ Root At)Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yy)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\YA c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YA;lia]. }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Copy BufA(Yn _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exact Watch]]].
Qed.
End Regions.
End QbUk.

Module Qbsk.
Import Qf3.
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
Import Qale QZs Qalx QayV.


Import QaHa.
Import QY Qan Qalf QaSK.
Import Qgj QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB Qai QcO Qsl Qcf QJ Qac Qag QaOO Qgp QmO Qajx QnF QjU QiS Qmz QcU Qic Qaa QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj QfR.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import Qb5h QlT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbUk QgK QaG Qaq.

Definition Yakg(msg p:word 64)(n:N):=p=msg /\n=176.

Lemma Ycz7 {F}(s:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
YZ s bs tx msg fence first(Yakg msg).
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds)Own.
pose proof(Bounds _ _ Own)as(Min & _).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[-> ->];lia]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l[-> ->]P].
pose proof(Ap _ _ c l Own P);unfold YS in *;lia.
Qed.
Section Regions.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Definition YguX(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfi -> ~List.In(w2n op)YmA ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\0<Ybh a ev 16) ->
Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->Ybx b msg.

Theorem YlKO input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
YiM head msg owns ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=Yi ->Yp0 start(lower+1) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,Ydx L head a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
YguX head lower ->
YguV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_ & JL & BO & Arr & _)Query Sub CodeStart Lights Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else.
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85). }
destruct Lights as(_ & _ & _ & _ & _ & Ready & _).
pose proof(Yanj start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes)as Memory.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:Ydx L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Missing].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(YtT head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(Ycz7 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yf9(Yakg msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_store_dispatch_region input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(Yakg msg)
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live))
(YfS bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage
Reg Away ltac:(intros p len0[-> ->];right;lia)Sponge
(Yd8 b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)
msg 176 addr(conj eq_refl eq_refl)ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Yzs input ctxt s0 k a bs tx log D(conj CodeStart(Qaj.YQ _ _ _ D))
(Yn _ _ _ _ _ _ Root At)Bs Ts Jname Fit).
Qed.
End Regions.
End Qbsk.

Module Qc7X.
Import Qf3.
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
Import Qale QZs Qalx QayV.


Import QaHa.
Import QY Qan Qalf QaSK.
Import Qgj QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB Qai QcO Qsl Qcf QJ Qac Qag QaOO Qgp QmO Qajx QnF QjU QiS Qmz QcU Qic Qaa QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj QfR.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import Qb5h QlT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbUk QgK QaG Qaq.

Import Qbsk.
Section Regions.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Definition YjTm(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfi -> ~List.In(w2n op)YmA ->evaluate(Yz,a)=(None,b) ->lower<clock b ->
Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\0<Ybh a ev 16) ->
Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->w2n op<>84 ->Ybx b msg.

Theorem YlKb input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,Ydx L head a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
YjTm head lower ->
YguX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_ & JL & BO & Arr & _)Sub Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85.
destruct(N.eq_dec(w2n op)84)as[Yes|No84].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85 No84). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:Ydx L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
pose proof(Ycz7 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yf9(Yakg msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
exact(history_sload_region input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA(proj1 Storage)
(Yakg msg)Away ltac:(intros p len0[-> ->];lia)
(Yakg msg)Reg msg 176 addr(conj eq_refl eq_refl) (conj eq_refl eq_refl)ltac:(lia)WordIn).
Qed.
End Regions.
End Qc7X.

Module QcMV.
Import Qf3.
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
Import Qale QZs Qalx QayV.


Import QaHa.
Import QY Qan Qalf QaSK.
Import Qgj QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB Qai QcO Qsl Qcf QJ Qac Qag QaOO Qgp QmO Qajx QnF QjU QiS Qmz QcU Qic Qaa QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj QfR.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import Qb5h QlT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbUk QgK QaG.

Import Qbsk.
Import Qgj Qho QdA QdJ Qb8 QaK Qbj Qap QaE Qqr Qk4 Qa5 QaQ QcO QJ Qag Qc7X Qgp QAa QmO QnF QiS Qgd QcU QN Qaq Qar QG Qbh Qad QcC Qae.
Section Regions.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Definition YhnO(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->
reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->List.In(w2n op)Ynv ->evaluate(Yz,a)=(None,b) ->
lower<clock b ->Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\0<Ybh a ev 16) ->
Yx a<>Yx s ->Ybx b msg.

Definition Yhnx(s:state 64 HostMemory.HostMemory)lower:=
forall a b,reached driver s Yz a ->eval a Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,a)=(None,b) ->lower<clock b ->Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->
(forall ev,YD a ev ->0<Ybh a ev 16) ->
(forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yvt a ev rec) ->
Ybx b msg.

Theorem YlJ8 input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,Ydx L head a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n YF<=w2n bs ->YiM head msg owns ->
(forall ev,YD head ev ->Ybh head ev 16=0) ->
panSem.code start=Yi ->YjL head lower L ->Yp0 start(lower+1) ->
YhnO head lower ->Yhnx head lower ->
YeMZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light Launch Destroy.
refine(QbUk.history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D Sub Site Key Bounds Active _).
refine(QbUk.history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Sub Site Key Bounds Sponge Query Empty Active _).
refine(QbUk.history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Code Fuel Active _).
refine(YlKO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Query Sub Code Light Active Stored _).
refine(YlKb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Active Stored _).
destruct Light as(_ & _ & Ready & _).
assert(Heads:forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->YbL start x)
by(intros x Past On Cut;exact(proj1(proj1(Active x Past On Cut)))).
intros a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 Operands Diff Excl N85 N84.
assert(N49:w2n op<>49)by tauto.
assert(N63:w2n op<>63)by tauto.
assert(N59:w2n op<>59)by tauto.
assert(N60:w2n op<>60)by tauto.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(Yanj start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
clear -Writer NotLog N93 N71 N49 N63 N59 N60 N84 N85 No255.
unfold Yfi in Writer;unfold YmA in NotLog;unfold Ynv.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End Regions.
End QcMV.

Module Qc7Y.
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
Import QaA QgD Quj QeD QfR Qas QdI QdJ Qb8 QeJ Qbj Qcc QaE QbQ QuH Qa5 QaQ QbS Qkv QlB Qai QcO Qsl Qcf QJ Qac Qag QoQ Qgp QbdL Qahw QmO QnF QjU QiS QV4 Qmz Qot Qje Qi0 QkL Qlr QcU Qic Qaa QN Qaq Qar QG Qaz Qad QpW QcC Qae.
Import Qgj Qqr QaK QQ QAa QvZ QwI Qau Qaj QbiF Qab.
Import Qbh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QcMV QlT.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition YhnZ(s:state 64 HostMemory.HostMemory)lower:=
forall a b(op:word 8),Ywf L s a b lower ->
reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->
lower<clock b ->Ydx L s a(lower+1) ->L a ->L b ->Ybx a msg ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\0<Ybh a ev 16) ->
Yx a<>Yx s ->Ybx b msg.

Theorem YlKu input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
w2n arr+128<=w2n tx ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
YhnZ head lower ->
YhnO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Heads Arr Sub Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold Ynv in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(YC2 a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Yy5 start a lower M(Qau.Yad _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|]]].
exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YA;lia].
Qed.
End History.
End Qc7Y.

Module QdIS.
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
Import QvZ QyJ Qho QdA QT QwI Qau QaK Qa1 Qap Qgx Qaj Qqr QQ QiT QaH QAa QbD4 Qak0 Qgd Qec Qk8 QdY Qay Qbh Qaw.
Import QaA QgD Quj QeD QfR Qas QdI QdJ Qb8 QeJ Qbj Qcc QaE QbQ QuH Qa5 QaQ QbS Qkv QlB Qai QcO Qsl Qcf QJ Qac Qag QoQ Qgp QbdL Qahw QmO QnF QjU QiS QV4 Qmz Qot Qje Qi0 QkL Qlr QcU Qic Qaa QN Qaq Qar QG Qaz Qad QpW QcC Qae.
Import Qalg QbZq Qmp Qkm QaCr QzO QnA QY QmD Qv7 QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Qam4 Qc7Y Qbsk QlT QbD4.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Theorem YlKm input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
Yb3 start lower ->YbH bs tx log bo arr floor ->
YiM head msg owns ->w2n(YE bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
YhnZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Sub.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
pose proof(Ycz7 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(YC2 a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Yy5 start a(lower+1)M(Qau.Yad _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Missing].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(YtT head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_ & _ & _ & _ & _ & Launch & _).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(Paid & Cr & Warm & _).
destruct Byte as[Kind|Kind].
{ pose proof(YcTu start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_ & JL & BO & Arr & _).
exact(history_paid_dispatch_word(Yakg msg)msg 176 addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(YfS bs tx msg fence first pre a ev Eq Target)Jname Fields Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
}
pose proof(YcTf input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_ & JL & BO & Arr & _).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yk0 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields & TxRows & _).
refine(history_creation_dispatch_word(Yakg msg)msg 176 addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)
D Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout
(YfS bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybo;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(Yxf a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply Ybo|exact Ra].
Qed.
End History.
End QdIS.

Module QdIT.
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
Import QaA QgD Quj QeD QfR Qas QdI QdJ Qb8 QeJ Qbj Qcc QaE QbQ QuH Qa5 QaQ QbS Qkv QlB Qai QcO Qsl Qcf QJ Qac Qag QoQ Qgp QbdL Qahw QmO QnF QjU QiS QV4 Qmz Qot Qje Qi0 QkL Qlr QcU Qic Qaa QN Qaq Qar QG Qaz Qad QpW QcC Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcMV Qbsk QlT QgK Qf3 QaR.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Theorem YlJH input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
YiM head msg owns ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->

(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
Yhnx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Every.
destruct Bounds as(_ & JL & BO & _).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(YfV a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Yb8 a pre(eq_sym Eq)Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya0(Yl pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yk0 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Missing].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(YtT head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Ycz7 a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yf9(Yakg msg)a).
{ intros wc it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a wc it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(YqU a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_destruct_head(Yakg msg)msg 176 addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l h
D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfS bs tx msg fence first pre a ev Eq Target)
Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)Storage
Reg Away(fun p len0 Q=>or_intror Q) (conj eq_refl eq_refl)WordIn ltac:(lia)).
Qed.
End History.
End QdIT.

Module Qa50.
Import Qih Qje.
Import Qf3.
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
Import Qale QZs Qalx QayV.


Import QaHa.
Import QY Qan Qalf QaSK.
Import Qgj QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB Qai QcO Qsl Qcf QJ Qac Qag QaOO Qgp QmO Qajx QnF QjU QiS Qmz QcU Qic Qaa QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj QfR.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import Qb5h QlT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbUk QgK QaG.

Import Qbsk.
Import Qgj Qho QdA QdJ Qb8 QaK Qbj Qap QaE Qqr Qk4 Qa5 QaQ QcO QJ Qag Qc7X Qgp QAa QmO QnF QiS Qgd QcU QN Qaq Qar QG Qbh Qad QcC Qae.
Import QcMV Qc7Y QdIS QdIT Qa1q Qcx Qec Qi0 Qan9 Qamz.
Section Regions.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


Theorem YbAX input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall p len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,Ydx L head a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n YF<=w2n bs ->YiM head msg owns ->
(forall ev,YD head ev ->Ybh head ev 16=0) ->
panSem.code start=Yi ->YjL head lower L ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
Yb3 start lower ->mapped start ->Yho start pl ->
w2n YF<=w2n pl ->w2n pl<=w2n arr+128 ->
YfhW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Every Seeds M Digit Low PL.
destruct(YcH _ _ _ U P)as(Uplus & Pplus).
destruct(Seeds lower(N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof Bounds as(_ & _ & _ & Arr & _).
refine(YjTj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M Site Digit PL Key Bounds _).
refine(YjTl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Low PL)Arr Fuel Active _).
refine(YlJ8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light _ _).
- refine(YlKu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Active Arr Sub _).
exact(YlKm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D Uplus Pplus Site Seeds Bounds Query Key Active Sub).
- exact(YlJH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Query Sub Active Every).
Qed.
End Regions.
End Qa50.

Module Qc7Z.
Import Qgf.
Import Qbp7 QdL QakC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QbL QGm QabO Q9E QT QU QOv Qc5 Qm5 Qap Qf7 QaE Qabj Qm4 QaV QQd QQ QgR QxN Qd7 Q9B Qao QJ QsC QcU QeX QN Qa3 QbaU Q8r QKb QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcf Qbe0 QaRk.
Import extra.
Import SourceSemantics.

Import QaA QgD Qb9 Qas QbF QdX QlB QP7 Qh5 Qaz QaO.

Import Qbrl QbSO Qb2Y Qbb4 Q9S QcU QaG Qar Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa3 QU Qc5 QY Qap Qae QaL Qad QT.
Open Scope N_scope.
Import Qbb4 QaxV QbP Qkr QaE Qm5 Qah Q5U.
Import Qb9F QbaU QP2 QKb QZ Qax Q9T.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Import Qc7p QTz QcW.
Import Qbp7 Qa90 QmO Qaa Qae QaaV Qya QmL QbK Qgf QakC Qh5.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma YjHe(pre en x z:state 64 HostMemory.HostMemory)child rec parent prev kind message rest site args body ls rt r:
mapped en ->Ybd en ->Yq9 pre en child rec parent prev kind message rest ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
lreach(Yh guestFn_finish_child)en site x ->YJ site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau call ->
(forall ev,YD x ev ->YG ev ->~Yajv call ev ->
Yb0O bs tx msg fence first x ev) ->
forall watch,YA msg 176 watch ->memory z watch=memory call watch.
Proof.
intros M EmptyEn(_ & _ & _ & _ & _ & _ & Low & Placed & High & Ev & Cur & Slot & _)Cover KeyGap Lex Here Enter call Body End R Packet watch Cell.
assert(Slot0:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Slot).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
assert(Empty:Ybd x)by exact(Yqg _ _ _ _ _(Yac _ _ _ _ Lex)EmptyEn).
assert(Args:Ya x(strlit "child")child /\YD x parent /\site=Yc0).
{ destruct(YaHe en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(YaNT en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot0)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YRP en ds P);exact Ev.
- split;[unfold Ya;rewrite(YRP en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot0)Eq)]. }
destruct Args as(Ch & Actual & ->).
destruct Here as(_ & <-).
destruct(YcG x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yee x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya1 call x bs tx msg fence first eq_refl _
(Yd4 call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(Yu5 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yb8 call x eq_refl(proj2 R))KeyGap).
- split.
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(YFq call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached Yc0 x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(classic(Yajv call parent))as[Zero|Nonempty].
- change(w2n hp<=scratchStart)in Lim.
pose proof L as(_ & _ & _ & _ & _ & _ & MF & FH & _).
exact(proj2(proj1(YbYl call z parent rv Mx Actual Placed Zero Body))watch ltac:(unfold YA in Cell;lia)).
- refine(Yf8e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles(Packet parent Actual Placed Nonempty)L Cover Visit Body watch _).
left;left;left;right;right;left;exact Cell.
Qed.
End Body.
End Qc7Z.

Module Qc70.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QdI QQO QG7 QuV QaV QQ Qab Qd7 Qao QJ QaFq QaOM Qabi QcU QN Qaq Qad Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.
Import QbPV.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(Yh guestFn_state_restore).

Theorem YlKy root:mapped entry ->
YbH bs tx log bo arr floor ->
YaOv entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reg call owns /\Yau call ->
forall p,YA msg 176 p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time(R & Links)p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcG s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YaSp call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_ & address & prior & Live & Floor).
destruct(Y0i call z _ Ev)as(last & W & _ & ->).
destruct(YJ2 call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds(YU7 call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
pose proof(YeJv call bs pl rows count bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior Live)as Group.
assert(Below:forall top,Yo call top ->w2n fence+(w2n first-w2n fence)<=w2n top).
{ intros top Q;change(Yo call hp)in H;unfold Yo in H,Q;rewrite H in Q;injection Q as <-;lia. }
assert(L:88<=w2n fence)by(pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx0 & _);lia).
exact(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)L ltac:(lia)Below Group)p
ltac:(unfold YA in *;lia)).
Qed.
End Writers.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qc5 QbF QaV QQ Q6E Qbf9 QaH Qd7 QJ QsC Q6u QcU QbSl QN Qaq Qay QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Lemma YlKz(x z:state 64 F)args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n msg+176 ->Ybd x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "set_retdata")args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold Yabb in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev & Active & Placed & Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _ & TF & FM & _);lia. }
refine(proj2(YdQ2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch)x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End(proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(QbSl.Yb9f x _ body ls rt(proj1 Mx)Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(YdQ0 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
Qed.

End Body.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qas Qh8 QdI Qc5 QbC QZe QMn Qcz QbF QbK QaV QQ Qab Qao QJ QaFq QbuP QbPN QMf QblT QsC QauK QcU Qaa QN Qaq Qa3 QG QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Import QbZk.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem YlKf initial(ep en:state 64 F)lower watch:
mapped initial ->reached QG.entry_call initial YfB ep ->mapped ep ->
reached YfB ep Qcz.finish_body en ->
Ybd en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbH bs tx log bo arr floor ->
YaOv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfB ->
YD4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB ->
Yag2 en bs tx msg fence first ->
YA msg 176 watch ->
Yf7H bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
Yey8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+ exact(Ydzk ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfB M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(YlKy ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfB M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R watch Cell).
- assert(Other:Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Ycvr en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(YbQ _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YdLN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0(Yn _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room
(Yqg _ _ _ _ _ At Empty)Enter Body End
(YaQc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB body _ Inside All)Other R).
+ exact(Four site f args x body ls rt o y(YfYp f Pick Kind Diff)Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qc70.

Module Qa4F.
Import Qa5.
Import QdA QbE Qbj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QgD Qas Qh8 Qep QU QdI QbC Qcz QiR QuV Qa1 QaV QQ QaQ Qab QcO QJ Qac Qb4W QaGD QaIY QaXc Qa0q QmO QnF QsC Qi0 Qec QcU Qic QN Qaq QcC.
Import QtU QbPN QauK QbK QbF Qaa.
Import QbZk QaFq Qbl8 QMf Qano QPb QaPc QG QaE.
Import Qb4X Qao Qa3.
Import Qaz Qbp7 QOv Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.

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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import QaaV Qc7Z Qc70 QbPV Qa1q QlT.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Theorem YbAY start s lower sel:
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YD4 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
base_addr start=n2w sourceBase ->w2n YF<=w2n bs ->w2n YF<=floor ->w2n YF<=w2n arr+128 ->
(forall en,reached driver s Qcz.finish_body en ->Ybt en log ->
forall p,YA msg 176 p ->
YV1 Qcz.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbH bs tx log bo arr floor ->
(forall a,Ydx L s a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start s lower sel ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
YeO dir(w2n arr+128) (w2n tx)sel x) ->
YYV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M0 Root Publish Addr Sponge Floor0 Arr Words M Room KeyBound Cover Bounds Storage Input Body Reads
a b At Done E Cut Origin(Ga & Sa)Live frames Head ep Epi Kind Path Arm Warm.
pose proof(proj1(proj1 Ga))as(h0 & os & fs & ws0 & Ptr & _ & Max & BL & TF & FM & MF & FH & _).
pose proof Bounds as(_ & _ & _ & ArrTx & _).
assert(Read:YeO dir(w2n arr+128) (w2n tx)sel a).
{ destruct Origin as(pre & Past & On & Tick & Same & Hist).
exact(Ym8 _ _ _ _ pre a Same(Reads pre Hist On ltac:(lia))). }
refine(YqU ep b msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p Cell.
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover _ _(or_introl(or_intror(conj eq_refl eq_refl)))).
assert(WordIn:YA fence(w2n first-w2n fence)p)by(unfold YA in *;lia).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:Ydx L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
pose proof(Y21 _ _ _ _ _ Read)as Keep.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:YjE a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(Yb0I bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi
(Ya40 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(Ya4A bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre & _ & _ & _ & Same & Bank & Seed) & Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max1 & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max1;unfold YA in Cell;lia. }
refine(YcTc ep b p lower(YP _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(YfV ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|
exact(Yb8 ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers & Stack).
split;[|exact Stack].
pose proof(YaP9 start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybd a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
refine(YcTm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (Yqg _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:YaOv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfB).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Ybsw bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:YD ep ev).
{ unfold YD;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Ybsy bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YP _ _ _ _ Epi Ma)Bounds Seed0
(YaaV ep site call eq_refl(@Ybo7 HostMemory.HostMemory ep ev q site args(YP _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(YaQc a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfB ep Path(Publish a At Names))as All.
refine(YlKf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YP _ _ _ _ Epi Ma)HereEn(Yqg _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yac _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(YlKz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YA in Cell;lia) (Yqg _ _ _ _ _(Yn _ _ _ _ _ _ ToEn Reach)Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+ exact(YcS4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o fence(w2n first-w2n fence)p Mx Own WordIn Below Enter Eval End Other Reg).
+ destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success & Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
* assert(Create:YaOs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower p).
{ refine(YcTe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _ Ma ToEn) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YA in Cell;lia)_).
refine(history_set_code_word start en lower Qcz.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At ToEn))
Sponge Floor0 Arr ltac:(unfold YA in Cell;lia) (ex_intro _ fence(ex_intro _ _(conj Own WordIn)))Cover _).
intros wide Sub.
pose proof(YlK Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)ToEn Names)as Je.
refine(history_code_updates Qcz.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p(path_mapped _ _ _ _ Ma ToEn) (fun u l I=>Sub u l(Cover u l I))Bounds Je
ltac:(split;reflexivity)Room fence _(Sub _ _ Own)ltac:(lia)WordIn _).
intros more Next.
exact(Words en(Yn _ _ _ _ _ _ At ToEn)Je p Cell more(fun u l I=>Next u l(Sub u l I))). }
exact(Create site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
* pose proof(Yn3 pre a en(Ymc pre a Same)
(Yn3 a ep en Protected(Ymc ep en Entry)))as High.
destruct(YWR start pre ep en Bank Kind Entry High)
as(child & rec & parent & prev & tag & pm & rest & Chain).
refine(YjHe bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
pre en x y child rec parent prev tag pm rest site args body ls rt o
(path_mapped _ _ _ _ Ma ToEn) (Yqg _ _ _ _ _ ToEn Empty)Chain
(fun u l I=>Cover u l(or_introl I))ltac:(lia)Lex AtX Enter Eval End Reg _ p Cell).
exact(Success site args x body ls rt o y Lex AtX Enter Eval End Ty Reg).
Qed.
End Driver.
End Qa4F.

Module Q8B.
Import Qa19.
Import QRj.
Import Qum.
Import Qaoi.
Import Qaoj Q5v.
Import QsC Qlc.
Import Qxz.
Import QuQ QaW.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Qlq Q7N.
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
Import Qye QHk.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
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
Import QaA Qb9 QfR Q8w QbR Qas Qcj QT QU QdI Qb7 Qk7 Qan Qbj QaE Qaj QbE Qa5 QQ QaQ Qcy Qab Qai QcO QeG QJ QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qcl Qft QcY Qaa QaR QN Qih QG Qbh Qaz QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1 Qa1.
Import QalI Qus Qgp Qae.
Import Qalf Qaly Qamz Qale.
Import QdJ Qar QmO QZs QlT Qdp.
Import Qajx Qam3.
Import QoQ.
Import QZC.
Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq Qcz.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX Qad.
Import Q8z.
Open Scope N_scope.
Import Qn2 Qmr Qaj1 Qlq QalJ.
Local Opaque evaluate Yi guestAst.

Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
 
Definition YxE(sys start finish:state 64 HostMemory.HostMemory)bs tx arr :=
forall q,target_clear sys bs tx arr q ->
forall c len,YV q c len ->w2n arr+128<=w2n c ->
forall a,YA c len a ->memory finish a=memory start a.

Import Q4L Qic QhX QnF QEJ QZ QaR Qac Qad QQ.

Lemma YbLV(last tailfin before:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(stop:word 64)owns:
mapped last ->Yl tailfin=Yl last ->
w2n msg+176<=w2n reservation ->w2n reservation+96<=w2n stop ->
owns reservation(w2n stop-w2n reservation) ->
Ybr last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop ->
YlH before bs pl rows n bo arr tx log buf ws dir floor reservation(w2n stop-w2n reservation).
Proof.
intros M End Room Size Owned R(_ & Dom & Byte & Write & Keys).
destruct(YfV last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End R)as(Tables & Packet).
pose proof Tables as(hp & _ & _ & _ & H & _).
assert(Mt:mapped tailfin)by(change(mapped(Yl tailfin));now rewrite End).
refine(YdKw tailfin before bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first
owns reservation(w2n stop-w2n reservation)Mt Packet H _(N.le_refl _)Tables Owned Room _ _ Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Outside;apply Write;intros i Small E;subst a.
rewrite Yq in Outside by(pose proof(w2n_lt stop);lia);lia.
Qed.

Import QaWk Qa1q Qa50 Qa4F.
End Q8B.
