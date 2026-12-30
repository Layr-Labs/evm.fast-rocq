From Candidate Require Import ProofBatch0000 ProofBatch0009 ProofBatch0004 ProofBatch0013 ProofBatch0014 ProofBatch0030 ProofBatch0043 ProofBatch0067 ProofBatch0071 ProofBatch0060 ProofBatch0055 ProofBatch0047 ProofBatch0078 ProofBatch0057 ProofBatch0093 ProofBatch0063 ProofBatch0054 ProofBatch0051 ProofBatch0069 ProofBatch0068 ProofBatch0079 ProofBatch0077 ProofBatch0130 ProofBatch0114 ProofBatch0129 ProofBatch0084 ProofBatch0124 ProofBatch0005 ProofBatch0133 ProofBatch0104 ProofBatch0126 ProofBatch0112 ProofBatch0125 ProofBatch0111 ProofBatch0076 ProofBatch0103 ProofBatch0022 ProofBatch0073 ProofBatch0035 ProofBatch0062 ProofBatch0042 ProofBatch0065 ProofBatch0120 ProofBatch0070 ProofBatch0075 ProofBatch0018 ProofBatch0015 ProofBatch0001 ProofBatch0072 ProofBatch0074 ProofBatch0016 ProofBatch0023 ProofBatch0052 ProofBatch0053 ProofBatch0061 ProofBatch0046 ProofBatch0037 ProofBatch0026 ProofBatch0024 ProofBatch0006 ProofBatch0012 ProofBatch0038 ProofBatch0034 ProofBatch0028 ProofBatch0044 ProofBatch0089 ProofBatch0080 ProofBatch0105 ProofBatch0132 ProofBatch0003 ProofBatch0123 ProofBatch0118 ProofBatch0045 ProofBatch0128 ProofBatch0087 ProofBatch0090 ProofBatch0066 ProofBatch0021 ProofBatch0059 ProofBatch0036 ProofBatch0091 ProofBatch0119 ProofBatch0056 ProofBatch0027 ProofBatch0083 ProofBatch0082 ProofBatch0081 ProofBatch0011 ProofBatch0020 ProofBatch0019 ProofBatch0064 ProofBatch0094 ProofBatch0098 ProofBatch0095 ProofBatch0099 ProofBatch0086 ProofBatch0088 ProofBatch0127 ProofBatch0085 ProofBatch0039 ProofBatch0116 ProofBatch0007 ProofBatch0058 ProofBatch0092 ProofBatch0107 ProofBatch0102 ProofBatch0100 ProofBatch0101 ProofBatch0108 ProofBatch0097 ProofBatch0041 ProofBatch0106 ProofBatch0131.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module QaAH.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaL Qaq Qe2 QbI Qco Qc9 QRU QDS.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QUC QfB QrA QNM QnP.

 
Definition YyS(R:word 64->N->Prop) (packet:word 64)b len:=
(R b len /\ len<>96) \/ (b=packet /\ len=96).

Lemma YlmT {F}(s t:state 64 F)hp top R old packet:
Y4x s hp R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
Yo t top ->aligned 3 top ->w2n top<=w2n Yy ->
(forall l,R l 24 ->forall a,YA l 24 a ->memory t a=memory s a) ->
Y4x t top(YyS R packet)packet.
Proof.
intros(Below & Data & Apart & Formed & Old & _)New Fit Ptr Al Lim Keep.
assert(Low:88<=w2n packet)by(destruct(Below old 96 Old)as(L & _ & H);lia).
assert(Word:w2n top<dimword 64)by apply w2n_lt.
assert(Lists:forall l,R l 24 ->exists d u c,Y86 t packet l d u c 40 /\R d(c*40)).
{ intros l Hl.
destruct(Formed l Hl)as(d & u & c & List).
pose proof(Data l d u c Hl List)as Hd.
destruct(Below l 24 Hl)as(_ & _ & L).
destruct(Below d _ Hd)as(_ & _ & B).
destruct(Ya9n s t old l d u c ltac:(lia)
(fun i I=>Keep l Hl _(YcSB l i I ltac:(lia)))List)as(V & U & C & W & Gap & _).
exists d,u,c;split;[|exact Hd].
refine(conj V(conj U(conj C(conj W(conj Gap _))))).
unfold Yc8X;lia. }
unfold Y4x.
refine(conj _(conj _(conj _(conj _ _)))).
- intros b len[(H & _)|(-> & ->)];[destruct(Below b len H)as(A & B & C)|];lia.
- intros l d u c[(H & _)|(_ & Bad)]List;[|discriminate].
destruct(Lists l H)as(base & used & slots & (V & _) & D).
destruct List as(V0 & _ & _ & _ & _ & _ & _ & Width).
destruct(Below base _ D)as(_ & _ & End).
pose proof(w2n_lt Yy)as Max.
destruct(YcE5 t l base used slots d u c V V0 ltac:(lia)ltac:(lia))as(-> & ->).
left;split;[exact D|lia].
- intros b k c j[(B & _)|(-> & ->)] [(C & _)|(-> & ->)].
+ exact(Apart b k c j B C).
+ right;left;destruct(Below b k B)as(_ & _ & L);lia.
+ right;right;destruct(Below c j C)as(_ & _ & L);lia.
+ left;auto.
- intros l[(H & _)|(_ & Bad)];[|discriminate].
destruct(Lists l H)as(d & u & c & List & _);exists d,u,c;exact List.
- exact(conj(or_intror(conj eq_refl eq_refl))(conj Ptr(conj Al Lim))).
Qed.
End QaAH.

Module QaGi.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaL Qaq Qe2 QbI Qco Qc9 QRU QDS.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QUC QfB QrA QNM QnP.


Import QaAH Qim QeE Qar.

 
Definition YaQZ(rows:word 64->table_instance->Prop) (R:word 64->N->Prop) (a:word 64):=
(exists l,R l 24 /\YA l 24 a) \/
(exists ad r,rows ad r /\(a=ad \/exists c k,YV r c k /\YA c k a)).

Theorem YcxZ {F}(s t:state 64 F)hp top rows R old packet(X:word 64->N->Prop):
YdxF s hp rows R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
Yo t top ->aligned 3 top ->w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YaQZ rows R a ->memory t a=memory s a) ->
Yazu X top rows(YyS R packet) ->
Yfd X t t top rows(YyS R packet)packet.
Proof.
intros((Rows & Pairs) & Regions)New Fit Ptr Al Lim Dom Byte Keep Sep.
refine(conj(conj _(conj Sep _))_).
- assert(Old:YavW t hp rows R).
{ split;[|exact Pairs].
intros ad r H.
destruct(Rows ad r H)as(Name & In & (Width & Row & Apart & Owned) & Rest).
assert(Same:forall c k a,YV r c k ->YA c k a ->memory t a=memory s a).
{ intros c k a Part Cell;apply Keep;right;exists ad,r;split;[exact H|right;exists c,k;auto]. }
split;[rewrite Keep;[exact Name|right;exists ad,r;auto]|].
split;[now rewrite Dom|split;[|exact Rest]].
exact(conj Width(conj(Yed s t hp r Row Dom Byte Same)
(conj Apart(YUS s t hp r _ _ Row Dom Same Owned)))). }
refine(Yewt t t hp top rows R _ Old ltac:(lia)eq_refl eq_refl(fun a _ _=>eq_refl)_ _).
+ intros b len[(H & _)|(-> & _)];auto.
+ intros l H;left;split;[exact H|discriminate].
- intros b len a H W;reflexivity.
- refine(YlmT s t hp top R old packet Regions New Fit Ptr Al Lim _).
intros l H a Cell;apply Keep;left;exists l;auto.
Qed.
End QaGi.

Module QIg.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaL Qaq Qe2 QbI Qco Qc9 QRU QDS.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QUC QfB QrA QNM QnP.


Import QaAH Qim QeE Qar.


Import QaGi QDZ QaR QrX QdL QaG Qa9 Qa4 Qaq QTJ.
Import lemmas.
Import ListNotations.

Definition Ybxs(rows:word 64->table_instance->Prop) (R:word 64->N->Prop)p len :=
(R p len /\len<>96) \/
exists ad r,rows ad r /\((p=ad /\len=24) \/YV r p len).

Lemma Ybxr rows R a:
YaQZ rows R a ->exists p len,Ybxs rows R p len /\YA p len a.
Proof.
intros[(l & H & C)|(ad & r & H & [->|(p & len & Part & C)])].
- exists l,24;split;[left;split;[exact H|discriminate]|exact C].
- exists ad,24;split;[right;exists ad,r;auto|unfold YA;lia].
- exists p,len;split;[right;exists ad,r;auto|exact C].
Qed.

Lemma YkFe {F} X(origin s:state 64 F)hp rows R out:
Yfd X origin s hp rows R out ->
forall p len,Ybxs rows R p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->YS c k p len.
Proof.
intros(((Rows & _) & Sep & _) & Below & _)p len[(H & Ne)|(ad & r & H & Case)].
- destruct(Below p len H)as(A & B & C);refine(conj A(conj B(conj C _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & Clear & _);exact(Clear p len H).
- destruct(Rows ad r H)as(_ & _ & (_ & Tr & _) & _ & A & End).
destruct Case as[(-> & ->)|Part].
+ refine(conj A(conj(N.le_refl _) (conj End _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj2(Clear ad r H)).
+ destruct(YAV s hp r p len Tr Part)as(L & W & B).
refine(conj L(conj W(conj B _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj1(Clear ad r H)p len Part).
Qed.

 
Lemma YfIF(p c:word 64)len k:
8<=len ->0<k ->
(forall a,YA p len a ->YS a 8 c k) ->
YS p len c k.
Proof.
unfold YA,YS;intros W K Clear.
destruct(N.le_gt_cases(w2n c)(w2n p)).
- specialize(Clear p ltac:(lia));lia.
- set(i:=N.min(w2n c)(w2n p+len-8)).
assert(E:w2n(n2w i:word 64)=i).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt c);lia]. }
specialize(Clear(n2w i)ltac:(rewrite E;unfold i;lia)).
rewrite E in Clear;unfold i in Clear;lia.
Qed.

Import Quo QAQ QzI QpL.

Definition Yno {F}(s:state 64 F)hp tab rows R X p len :=
Ybxs rows R p len \/
YRO s hp tab 20 24(Yuv rows R X)p len.

Lemma Y6z {F} X(origin s:state 64 F)hp rows R out tab:
Yfd X origin s hp rows R out ->
YiX s hp tab rows R X ->
forall p len,Yno s hp tab rows R X p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->YS c k p len.
Proof.
intros Group(_ & Floor & Accounts)p len[J|J];assert(88<=sourceBase)by(vm_compute;discriminate).
- exact(YkFe X origin s hp rows R out Group p len J).
- assert(Away:forall c k,X c k ->YS c k p len).
{ intros c k O;destruct(YIf s hp tab(Yuv rows R X) (YE3 rows)
(Yuv rows R X)p len c k Accounts J(or_intror(or_introl O)));[now right|now left]. }
destruct J as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
pose proof(QzI.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
destruct Layout as((Tn & No & _) & Tk & Kn & _).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat split;try assumption;lia.
Qed.

Lemma Yc8a {F} X(origin s:state 64 F)hp rows R out tab bs tx msg fence first owns:
Yfd X origin s hp rows R out ->
YiX s hp tab rows R X ->
YZ s bs tx msg fence first owns ->
Yje s bs tx msg owns X ->
YZ s bs tx msg fence first(Yno s hp tab rows R X).
Proof.
intros Group Accounts(h & old & fresh & warm & Ptr & A & Lim & BL & TL & MF & Ff & Fh & B & T & O & F0 & W & G & ND & _)Cover.
pose proof Group as(_ & _ & _ & _ & _ & _ & H & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros p len J;destruct(Y6z X origin s hp rows R out tab Group Accounts p len J)as(L & K & U & _);auto]].
split;[|exact(proj2 G)].
intros r I;pose proof(proj1(proj1 G r I))as Ready;split;[exact Ready|].
intros c k p len J Part.
destruct(Y6z X origin s hp rows R out tab Group Accounts c k J)as(_ & Width & _ & Away).
assert(Wide:8<=len).
{ destruct Ready as(_ & _ & Stride & _).
destruct Part as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];nia. }
assert(Disjoint:YS p len c k).
{ apply YfIF;[exact Wide|lia|].
intros a Cell.
destruct(Cover hp old fresh warm Ptr O F0 W G a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ p(ex_intro _ len(conj I(conj Part Cell)))))))))
as(b & n & D & Fit).
specialize(Away b n D);unfold YA in Fit;unfold YS in *;lia. }
unfold YS in *;tauto.
Qed.

Definition YAC(P:word 64->N->Prop) (c:word 64)k:=
forall p n,P p n ->YS c k p n.
End QIg.

Module Q85.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaL Qaq Qe2 QbI Qco Qc9 QRU QDS.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QUC QfB QrA QNM QnP.


Import QaAH Qim QeE Qar.


Import QaGi QvM Qpv Qc4 Qd2.

 
Definition YWB(old X:word 64->N->Prop) (hp top packet:word 64):=
forall b n,X b n ->
88<=w2n b /\24<=n /\w2n b+n<=w2n top /\YS b n packet 96 /\
(w2n hp<=w2n b \/exists c k,old c k /\w2n c<=w2n b /\w2n b+n<=w2n c+k).

Import QIg.
Lemma Yc5b {F}(origin s:state 64 F)old hp top rows R out packet X(dir:word 64):
Yfd old origin s hp rows R out ->YWB(YAC(Yno s hp dir rows R old))X hp top packet ->
Yazu X top rows(YyS R packet).
Proof.
intros(((Rows & _) & Sep & _) & Below & _)Reserve b n Own.
destruct(Reserve b n Own)as(L & Size & Hi & Packet & Class).
refine(conj L(conj Size(conj Hi _))).
destruct Class as[New|(c & k & Prior & Lo & End)].
- split.
+ intros p len[(H & _)|(-> & ->)];[|exact Packet].
right;destruct(Below p len H)as(_ & _ & Bound);lia.
+ intros ad r H.
destruct(Rows ad r H)as(_ & _ & (_ & Row & _) & _ & _ & Bound).
split;[|right;lia].
intros p len Part;right;pose proof(Yil s hp r p len Row Part);lia.
- split.
+ intros p len[(H & Ne)|(-> & ->)];[|exact Packet].
specialize(Prior p len(or_introl(or_introl(conj H Ne))));unfold YS in *;lia.
+ intros ad r H;split.
* intros p len Part;specialize(Prior p len(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_intror Part))))))).
unfold YS in *;lia.
* specialize(Prior ad 24(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_introl(conj eq_refl eq_refl)))))))).
unfold YS in *;lia.
Qed.

Lemma Yc5a {F}(origin s:state 64 F)old hp rows R out packet
records zones records0 zones0:
Yfd old origin s hp rows R out ->
YkA rows R records0 zones0 ->
(forall ad,records ad ->records0 ad \/w2n hp<=w2n ad) ->
(forall b len,YJH records zones b len ->YJH records0 zones0 b len \/w2n hp<=w2n b) ->
Yaoh records zones packet 96 ->
YkA rows(YyS R packet)records zones.
Proof.
intros(((Rows & _) & _) & Below & _)Private Ads Zones(Packet & Apart)c k Piece.
assert(Old:R c k \/(exists ad r,rows ad r /\YV r c k) \/ (c=packet /\k=96)).
{ destruct Piece as[[(H & _)|Same]|Seg];auto. }
destruct Old as[H|[H|(-> & ->)]].
- destruct(Private c k(or_introl H))as(A & Z).
destruct(Below c k H)as(_ & _ & End).
split.
+ intros ad R0;destruct(Ads ad R0)as[K|K];[exact(A ad K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- destruct(Private c k(or_intror H))as(A & Z).
destruct H as(ad & r & Member & Seg).
destruct(Rows ad r Member)as(_ & _ & (_ & Row & _) & _).
pose proof(Yil s hp r c k Row Seg)as End.
split.
+ intros a R0;destruct(Ads a R0)as[K|K];[exact(A a K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- split;[exact Packet|].
intros b len(ad & i & Key & Zone);exact(Apart ad i b len Key Zone).
Qed.
End Q85.

Module QaEl.
Import Qaq QnP QsV.
Import QuV.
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
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT Qar Qad QJ Qac.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaAH Q85 QzI QIg.

Lemma YcGC(s t:S)hp top dir registry R old packet X:
YiX s hp dir registry R old ->
YWB(YAC(Yno s hp dir registry R old))X hp top packet ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->
(forall c k,YRO s hp dir 20 24(Yuv registry R old)c k ->
forall a,YA c k a ->memory t a=memory s a) ->
YiX t top dir registry(YyS R packet)X.
Proof.
intros(_ & Low & A)Reserve New Fit Dom Byte Name Keep.
destruct(YI1 _ _ _ _ _ A)as(ks & ns & ord & half & AT).
refine(conj Name(conj Low(Y0C _ _ _ _ _ ks ns ord half _))).
refine(Y66 s t hp top dir _ _ _ _ ks ns ord half AT ltac:(lia)Dom Byte _ _(fun _ V=>V)).
- intros c k a Part Word.
exact(Keep c k(YT9 s hp dir _ _ ks ns ord half c k AT Part)a Word).
- apply Y6C;intros p len Own c k Seg.
pose proof(YT9 s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
assert(End:w2n c+k<=w2n hp).
{ destruct Piece as(keys & nodes & order & pos & cap & Layout & Bound & _ & _ & _ & Part).
exact(table_segments_fit s _ _ _ _ _ _ _ _ hp Layout Bound c k Part). }
destruct Own as[[(Private & _)|(-> & ->)]|[Held|Member]].
+ exact(YIf _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
+ left;lia.
+ destruct(Reserve p len Held)as(_ & _ & _ & _ & [Fresh|(b & n & Prev & Start & Stop)]).
* left;lia.
* pose proof(Prev c k(or_intror Piece))as Apart.
unfold YS in *;lia.
+ exact(YIf _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.
End QaEl.

Module QaRl.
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


Import QaAG QaAH QaGi QaEl QIg Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

 
End QaRl.

Module Q7e.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Local Example history_keeps_directory:
keeps_key(strlit "bal_accounts")YgW body=true.
Proof. vm_compute;reflexivity. Qed.
End Q7e.

Module QaHF.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaL Qaq Qe2 QbI Qco Qc9 QRU QDS.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QUC QfB QrA QNM QnP.


Import QaAH Qim QeE Qar.


Import QaGi QDZ QaR QrX QdL QaG Qa9 Qa4.
Import ListNotations.

Import QahL QIg QpL.
Import Q7c QcvE.
Import QKU.
Import SourceSemantics.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaf QG Qab Qaa Qai Qam QL1 Qb0 Qac QWl QiK Qwk.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QvY.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI Qd5 QaZ Qlz Qc0 Qbu QaN Qav Qbs Qey.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qh6.
Import QzP QbJ Qcg.
Import Qei Qag Qcv QPD Qfo QdF.
Import QqW Qcb QbW QbT Qbb QaI QaO.
Import QaBk Q8e QUb.
Import Qbe.
Import extra.
Import QaC Qat QaP QbL QaF QgV Qfw Qc7 Qbd QaJ.
Import Qbl QcG QkH Qg0 QbG.
Import Qg7 QfO.
Import Qlf QlQ QlR QiA QfJ Qdk QcD Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE QaS.
Import QhT Qfu.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.

Import QaY.
Import Qnd Qs5 QXj.
Import QtH.
Import QXM QaYz Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 Qbx.
Import QtA Qeu QNj QPz.
Import QaTi QajG Qr3 Qb4c.
Import QMQ Qatu QbKD QtB Qayq.
Import Qb4d QbDy QEb QwS Qix Qk2.
Import QazM Qyv QsV Qzi Qagz.
Import QbYN Qbxh Qi4.
Import Qes QcvF Qaro QaA QbC Qas QfG.
Import Qg6.
Import QfR.
Import QAh.
End QaHF.

Module QacQ.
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
Import Parameters.
Import alignment.
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaL Qaq Qe2 QbI Qco Qc9 QRU QDS.
Import QTJ QTU QT4.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QUC QfB QrA QNM QnP.


Import QaAH Qim QeE Qar.


Import QaGi QDZ QaR QrX QdL QaG Qa9 Qa4 Qaq QTJ.
Import lemmas.
Import ListNotations.

Import QIg QrJ Qac Qi4 QAQ QpL Quo.


Lemma Yb8G {F} X(origin last en z finish sys:state 64 F)hp rows R packet tab(h:word 64):
Yfd X origin last hp rows R packet ->
YiX last hp tab rows R X ->
Yl en=Yl last ->
Yb0(Yno last hp tab rows R X)en z ->
Yl sys=Yl finish ->w2n hp<=w2n h ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->
Yb0(Yno last hp tab rows R X)last sys.
Proof.
intros Group Accounts E Keep S Le Mark p len a Part W.
destruct(Y6z X origin last hp rows R packet tab Group Accounts p len Part)as(_ & _ & End & _).
transitivity(memory finish a);[exact(f_equal(fun x=>memory x a)S)|].
rewrite Mark;[|unfold YA in W;lia|].
2: { intros Eq;subst a.
destruct Group as(((Rows & _) & _) & Below & _ & Sep & _ & Out & _).
destruct(Below packet 96 Out)as(_ & _ & Bound).
pose proof(Yq packet 40 ltac:(pose proof(w2n_lt hp);lia))as Off.
unfold YA in W.
destruct Part as[[(L & Ne)|(ad & r & H & Case)]|Table].
- destruct(Sep packet 96 p len Out L)as[(_ & Eq)|Apart];[congruence|unfold YS in Apart;lia].
- destruct(Rows ad r H)as(_ & _ & (_ & _ & Clear & _) & Free & _).
destruct Case as[(-> & ->)|Part].
+ specialize(Free packet 96 Out);unfold outside_bytes in Free;lia.
+ specialize(Clear packet 96 p len Out Part);unfold YS in Clear;lia.
- pose proof(YIf last hp tab(Yuv rows R X) (YE3 rows)
(Yuv rows R X)p len packet 96(proj2(proj2 Accounts))Table(or_introl Out))as Apart.
unfold YS in Apart;lia. }
rewrite(Keep p len a Part W);exact(f_equal(fun x=>memory x a)E).
Qed.
End QacQ.

Module QPO.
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

Import QcH Qbb QtA Qa9 QZU QuY QLT QdM QN Qar Qa4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import QqJ QgA Qaq Qi4 Qaz.

 
Definition scan_window(base pos:word 64):table_instance:=
{|Yv:=base;Yas:=8;table_lanes:=1;
table_arrays_at:={|array_keys:=base;array_nodes:=base;array_order:=pos;array_half:=1|}|}.

Lemma Yg2j(P:word 64->N->Prop) (tx:word 64):
(forall p n,P p n ->24<=n /\w2n p+n<=w2n tx) ->
(exists base n,P base n /\96<=n) ->
forall p n a,P p n ->YA p n a ->
exists q, (forall c k,YV q c k ->24<=k /\
exists b len,P b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len) /\
exists c k,YV q c k /\YA c k a.
Proof.
intros Bounds(base & size & Buf & Big)p n a Piece W.
destruct(Bounds p n Piece)as(Min & Upper).
set(i:=N.min(w2n a)(w2n p+n-24)).
set(pos:=n2w i:word 64).
assert(H:w2n pos=i).
{ unfold pos;rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt a);lia]. }
unfold YA in W.
exists(scan_window base pos);split.
- intros c k Case.
change((c=base /\k=88) \/ (c=base /\k=24) \/ (c=base /\k=96) \/ (c=pos /\k=24))in Case.
destruct Case as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];split;try lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists p,n;unfold i in *;repeat split;try assumption;lia.
- exists pos,24;split;[right;right;right;split;reflexivity|].
unfold YA;unfold i in *;lia.
Qed.
Definition YXg(sys:S)bs(tx arr:word 64) (P:word 64->N->Prop) :=
(forall c len,P c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx) /\
(exists base n,P base n /\96<=n) /\
(exists w prev,YaA sys w prev /\forall b k c len,YV prev b k ->P c len ->YS b k c len) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(YaP u bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay u hp r) ->
forall r,List.In r old ->forall b k c len,YV r b k ->P c len ->YS b k c len).

Theorem YbEd(sys s t:S)bs tx arr P:
w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->
YXg sys bs tx arr P ->
(forall q,target_clear sys bs tx arr q ->
forall c k,YV q c k ->w2n arr+128<=w2n c ->
forall a,YA c k a ->memory t a=memory s a) ->
Yb0 P s t.
Proof.
intros Floor Key(Bounds & Buffer & (w & prev & Cache & Gap) & Rows)Keep p n a Piece W.
destruct(Yg2j P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)
as(q & Cover & c & k & Seg & Cell).
assert(Limits:forall b len,YV q b len ->
w2n arr+128<=w2n b /\24<=len /\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size & d & m & D & L & R).
specialize(Bounds d m D);lia. }
refine(Keep q _ c k Seg(proj1(Limits c k Seg))a Cell).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yc5;specialize(Limits d m Part);lia.
- split.
+ exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Gap b len e l B E);unfold YS in *;lia.
+ intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YS in *;lia.
Qed.
End QPO.

Module Qar9.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QUD QLT QdM QtA QqW Qaz QgA Qbx Qaq Qar QY QZ Qi4.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QPO QIg QnP QpL QMy QnS Qn8 QuY QcH Qa4 QaL Qae Qbb.
End Qar9.

Module QdIU.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QUD QLT QdM QtA QqW Qaz QgA Qbx Qaq Qar QY QZ Qi4.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QPO QIg QnP QpL QMy QnS Qn8 QuY QcH Qa4 QaL Qae Qbb.

Import QqJ Q0S.
Import finite_map.

 
Theorem YkY5(last z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ws ix:
Yay last hp ix ->
w2n arr+128<=w2n(Yv ix) ->
w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
Yhn z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,YV ix b k ->oldOwn b k) ->
YaA last ws item ->YaA sys world item ->
(forall v q,YaA last v q ->forall b len c k,
YV ix b len ->YV q c k ->w2n bs<w2n c+k ->
YS b len c k) ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
target_clear sys bs tx arr ix.
Proof.
intros R Floor Order KeyBound Before Age Upper Top Packet Inc Start Live Cache Write.
assert(Span:forall c len,YV ix c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(Yc1 last hp ix c len R Part)as(A & C).
destruct R as(Base & _ & Stride & Contents).
pose proof(YgU last hp _ _ _ _ Contents Base Stride c len Part)as(_ & B & _);lia. }
split;[intros c len Part;specialize(Span c len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yc5;specialize(Span d m Part);lia.
- split.
+ exists world,item;split;[exact Live|].
intros b k c len Seg Part.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
* specialize(Cache ws item Start c len b k Part Seg High);unfold YS in *;lia.
* left;specialize(Span c len Part);lia.
+ intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & Gap & Bounds & _ & Key & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->Yj sys bs i=Yj z bs i).
{ intros i Bound;unfold Yj;apply Write.
- rewrite Yq by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->Yay z h0 q ->Yb0(YV q)z sys).
{ intros q In ReadyQ p width a Piece0 Cell.
pose proof(proj2(Yc1 z h0 q p width ReadyQ Piece0))as Fit.
pose proof(proj2(Group q In)packet 96 p width Packet Piece0)as Away.
unfold YA in Cell;unfold YS in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia. }
pose proof(Ye39 z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
* destruct(Y4S z build bs tx h0 previous Rows Ready
(Ycb z sys build bs tx Seed FromSys)ht old Table Fresh r I b k Seg Early)
as(q & Q & Piece).
destruct(proj2(Group q(in_or_app _ _ _(or_introl Q)))c len b k(Inc c len Part)Piece);[now right|now left].
* right;specialize(Span c len Part);lia.
Qed.
End QdIU.

Module QaqD.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QUD QLT QdM QtA QqW Qaz QgA Qbx Qaq Qar QY QZ Qi4.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QPO QIg QnP QpL QMy QnS Qn8 QuY QcH Qa4 QaL Qae Qbb.

Import QqJ Q0S.
Import finite_map.

Import QdIU QZl QbW Qcb QUC QbM Qxh.
Import panProps.

 
Theorem Ybhb(last origin z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ix registry regions X:
Yfd X origin last hp registry regions packet ->
Yay last hp ix ->
(forall b k,YV ix b k ->X b k) ->
w2n arr+128<=w2n(Yv ix) ->
w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
Yhn z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,YV ix b k ->oldOwn b k) ->
Yb0(YV ix)last z ->
memaddrs sys=memaddrs last ->be sys=be last ->
FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
YEi sys bs ->YaA sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
Yay sys tx ix /\ target_clear sys bs tx arr ix.
Proof.
intros((_ & Sep & _) & _ & _ & _ & _ & Region & _)Ready Covered Floor Order Key Before Age Upper
Top Packet Inc Kept Dom Byte Name(q & Named & Read & Cache)Live Write.
assert(At:forall bound:word 64,w2n hp<=w2n bound ->Yay sys bound ix).
{ intros bound Grow;destruct Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(Yfr last sys hp bound _ _ _(table_lanes ix)_
Contents Grow Width eq_refl Dom Byte _)))).
intros b len a Part Cell.
destruct(Sep b len(Covered b len Part))as(_ & _ & End & Apart & _).
specialize(Apart packet 96 Region).
refine(eq_trans(Write a _ _) (Kept b len a Part Cell));unfold YA in Cell;[lia|].
intros ->;unfold YS in Apart.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
rewrite Yq in Cell by(pose proof(w2n_lt h0);lia);lia. }
rewrite Named in Name;injection Name as Same.
rewrite Same,(Yqh sys h0 ix(YaO sys h0 ix(At h0 Age)))in Read.
subst q;split;[apply At;lia|].
exact(YkY5 sys z sys bs arr tx packet h0 h0 previous prior oldOwn oldTx world item world ix
(At h0 Age)Floor Order Key Before(N.le_refl _)Upper Top Packet Inc Live Live Cache Write).
Qed.
End QaqD.

Module Qc71.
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
Import QaA Qbx QcH QE4 QbM Qew Qas Qyv QY QT Qah QcD QbC QZ Qagz QQ QahL Qaf QJ QZl Q0S Qzi Qix QN Qaq Qar QG QazM Qaz QsV QwS QtB QrX QqW Qabe Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QaqD QqJ QaoR QtA Qi4 QnP QcH QwY QAk QUC Qad.

Theorem YjFP(initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
YTX s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
Yia s tx hp0 outer sources ->YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
YjJ s bs tx buf arr ->Yl6 s msg ->named_storage_index_covered s X ->
96<=bytes ->(forall r,List.In r sources ->Yas r=32 ->w2n packet+96<=w2n(Yv r)) ->
w2n bs+80<=w2n arr+128 ->w2n bs+80<=w2n packet ->
Yo z h ->w2n h<=w2n bound ->
memaddrs sys=memaddrs s ->be sys=be s ->
FLOOKUP(globals sys)(Yae true)=FLOOKUP(globals s)(Yae true) ->
YEi sys bs ->YaA sys world item ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
exists ix,FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yay sys bound ix /\target_clear sys bs bound arr ix /\
w2n arr+128<=w2n(Yv ix) /\(forall b k,YV ix b k ->X b k).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Cover Big Late OrderB RoomB Hp Bound Dom Byte Key Cache LiveSys Write.
destruct(YTm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & Apart).
pose proof(YcCz s bs tx msg fence first owns buf arr hpt st(proj1 Reg)
Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yas r=32 ->Yat(YV st)r).
{ intros r I Width;apply YCx;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(Yb3I initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)
as(_ & (region & Inc & Keep & _) & _).
destruct(Yeci initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep Big Late)
as(top & previous & prior & oldOwn & Top & _ & Packet & More & (limit & _ & Limit & Grow) & _).
assert(top=h)by(pose proof(proj1 Top)as H;unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst top.
specialize(Grow hpt Ht).
assert(Low:w2n arr+128<=w2n(Yv st)).
{ destruct(proj1 Reg)as(hp & old & fresh & warm & H & Al & Cap & B & Gl & F & Msg & End0 & Bs & Ts & Bl & Tr & W & Group & _).
unfold Yo in Ht,H;rewrite Ht in H;injection H as <-.
exact(proj1(Protected hpt old fresh st Ht Bl Tr
(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Name Live)). }
pose proof(Cover hpt st Ht Name Live)as Covered.
pose proof Reg as(_ & hp & parts & records & zones & old & fresh & index & A & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (start & registry' & regions & Group0 & _) & _) & _).
unfold Yo in Ht,A;rewrite Ht in A;injection A as <-.
assert(Kept:Yb0(YV st)s z).
{ intros b k a Part Word;exact(Keep b k a(Inc b k(or_intror(or_intror Part)))Word). }
pose proof(Ybhb s start z sys bs arr bound packet hpt h previous prior oldOwn tx world item st registry' regions X
Group0 Live Covered Low OrderB ltac:(lia)RoomB ltac:(lia)Bound Top Packet More Kept Dom Byte(eq_trans Key Name)
Cache LiveSys Write)as(Ready & Clear).
exists st;exact(conj(eq_trans Key Name)(conj Size(conj Ready(conj Clear(conj Low Covered))))).
Qed.
End Qc71.

Module QZu.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import QaA Qbx QcH QE4 QbM Qew Qas Qyv QY QT Qah QcD QbC QZ Qagz QQ QahL Qaf QJ QZl Q0S Qzi Qix QN Qaq Qar QG QazM Qaz QsV QwS QtB QrX QqW Qabe Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Q3d QayU Qn8 QnP QpL Qxh QwY Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QYJ Qahu QtA Qa4 Q0S.

Import QYS QIg QaHF QacQ QaA Qae QvM QalG Qvu Qi4.

 
Definition Yg0T(sys:S)bs(arr:word 64)item(last:S)hp dir origin packet registry regions records zones X :=
exists ws pl msg,
Yfd X origin last hp registry regions packet /\
YiX last hp dir registry regions X /\
YkA registry regions records zones /\
YgI last ws bs pl msg X item /\
X(n2w 88)(w2n arr+128-88) /\
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\
Ya3N sys bs hp /\
(forall top,Yo sys top ->w2n hp<=w2n top) /\
memaddrs sys=memaddrs last /\be sys=be last /\
Yb0(Yno last hp dir registry regions X)last sys.

Import QPO Qar9 QaoR QaG.
Import Qc4 QDZ.
Import QahL Q7c Qaro QdJ Qab QQ QZ Qaa QY.

Import Qc71 QCI QRO QqJ.

Definition Ycac(sys:S)bs tx arr(oldX:word 64->N->Prop) :=
exists ix,FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yay sys tx ix /\target_clear sys bs tx arr ix /\
w2n arr+128<=w2n(Yv ix) /\(forall b k,YV ix b k ->oldX b k).

Definition Yg0V(last sys:S)hp dir packet bs arr buf records zones X :=
exists pl rows n bo tx log cell floor stop msg fence first parts,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ykf last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
Ydc last bs tx buf arr msg owns X /\
YcF last hp dir parts records zones /\
YjJ last bs tx buf arr /\Y2Q last sys dir /\YKt last sys /\
YatW last bs /\Yl6 last msg /\YaZI last sys /\
(exists st,FLOOKUP(globals last)(Yae true)=Some(ValWord(Yv st)) /\
Yas st=60 /\Yq3 last hp parts records zones st) /\

(forall bound,Yo sys bound ->YEi sys bs ->Ycac sys bs bound arr X).
End QZu.

Module QaoG.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

 
Definition YaJ1(registry:word 64->table_instance->Prop)
(regions:word 64->N->Prop) (b:word 64)n:=
forall c k,regions c k \/ (exists ad r,registry ad r /\YV r c k) ->
YS b n c k.
Definition YbWb registry regions:=fun ad=>YaJ1 registry regions ad 40.
Definition YbWd registry regions:YzA:=fun _ _=>YaJ1 registry regions.




 
Definition Ydqj(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX records0 zones0 :=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,
YjJ b bs tx buf arr /\Ybx b msg /\YAj b /\
Yq0 sys b /\named_storage_index_covered b X /\
Ydc b bs tx buf arr msg owns X /\
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
YWB oldX X hp0 hp packet /\
(forall ad,records ad ->records0 ad \/w2n hp0<=w2n ad) /\
(forall c k,YJH records zones c k ->YJH records0 zones0 c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) .
End QaoG.

Module Qcw4.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qjj QdJ Qc4 Qar Qaq Qa4 QbM QbW Qcb.

Import QmA Qxe QfB QY QZ Qae.
Import Qva.
Open Scope N_scope.


 
Definition YdW5(zs:YzA)(area:word 64->N->Prop):YzA:=
fun ad k b len=>Ywc(zs ad k)b len /\ Ywc area b len.

Lemma Yg6p {F}(s:state 64 F)hp dir ps rs zs area:
YcF s hp dir ps rs zs ->Yax0 s rs area ->
YcF s hp dir ps rs(YdW5 zs area).
Proof.
intros(H & Name & Low & Bounds & Index & [At Rc Cov Sep Pair Fit])Reads.
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Head & Buf).
destruct(Reads ad A k)as(r & q & m & c & S & (D & _ & C) & _ & _ & _ & _ & _ & Room & Hd & Data).
rewrite Slot in S;injection S as <-.
destruct W as(D0 & Count & C0);rewrite D0 in D;injection D as <-.
rewrite C0 in C;injection C as Eq.
pose proof(w2n_lt Yy)as Limit.
rewrite !N.mod_small in Eq by nia;subst c.
exists l,d,n,cap;split;[exact Slot|split;[unfold YfF;auto|]].
do 6(split;[assumption|]);split.
+ exists l,24;split;[split;assumption|lia].
+ exists d,(cap*Ywv k);split;[split;assumption|lia].
- exact Rc.
- intros ad k b n A[(p & m & Z & L & U)_].
destruct(Cov ad k p m A Z)as(q & r & Q & B & E);exists q,r;split;[exact Q|lia].
- intros ad peer k b n A B[(p & m & Z & L & U)_].
specialize(Sep ad peer k p m A B Z);unfold YS in *;lia.
- intros ad peer i j A B Diff b n p k[(q & m & Z & L & U)_] [(r & t & T & E & G)_].
specialize(Pair ad peer i j A B Diff q m r t Z T);unfold YS in *;lia.
- intros ad k b n A[(p & m & Z & L & U)_];specialize(Fit ad k p m A Z);lia.
Qed.
End Qcw4.

Module Qa94.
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
Open Scope N_scope.

Import QnS Quo QAQ QpL QIg Qgp Qi4.

 
Lemma Yg1D {F}(s:state 64 F)hp dir registry R X parts b n:
YiX s hp dir registry R X ->
YRO s hp dir 20 24 parts b n ->
Yno s hp dir registry R X b n.
Proof.
intros(_ & _ & Accounts)(ks & ns & ord & pos & cap & Layout & Limit & Min & Count & Sep & Piece).
right;exists ks,ns,ord,pos,cap;do 4(split;[assumption|]);split;[|exact Piece].
apply Y6C;intros p len Own c k Seg.
refine(YIf s hp dir _ _ parts c k p len Accounts _ Own).
exists ks,ns,ord,pos,cap;repeat first[assumption|split].
Qed.

Theorem YdVm {F}(s t:state 64 F)hp top dir registry R X parts records zones:
YiX s hp dir registry R X ->
YcF s hp dir parts records zones ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
Yb0(Yno s hp dir registry R X)s t ->
Ym3 t top dir 20 24 parts(fun _ ad=>records ad).
Proof.
intros Accounts(_ & _ & _ & _ & Index & _)Grow D B Keep.
refine(YeoN s t hp top dir 20 24 3 parts parts records Index Grow D B eq_refl
(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros b n P a W;exact(Keep b n a(Yg1D s hp dir registry R X parts b n Accounts P)W).
Qed.

Lemma YcAy {F}(s:state 64 F)hp tab parts records zones more others:
YcF s hp tab parts records zones ->
Ym3 s hp tab 20 24 more(fun _ ad=>others ad) ->
YcF s hp tab parts(fun v=>records v /\others v)zones.
Proof.
intros(H & N & L & B & Index & Lists)Alt.
refine(conj H(conj N(conj L(conj B(conj(Yf7m s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.
End Qa94.

Module Qc72.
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
Open Scope N_scope.

 
Lemma YjEF {F}(s x:state 64 F)top hp tab parts records more others:
Ym3 s hp tab 20 24 parts(fun _ v=>records v) ->
Ym3(set_memory(memory s)x)top tab 20 24 more(fun _ v=>others v) ->
Ym3 s hp tab 20 24 parts(fun _ v=>records v /\ others v).
Proof.
intros[E|(Live & ns & nx & Nodes & Next & Values)]Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
- pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
change(QY.Yj s tab 64=Word(n2w 1))in One;rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(QY.Yj s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;change(QY.Yj s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).
Qed.


Import Qlq Qmr Qva Q4F Qyo Quo QZ Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YgIf(x tailfin before b:S)dir area tx packet stop bs pl rows count bo arr log buf msg fence first hp parts records:
YdE x dir(YcO area tx) ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows count bo arr tx log buf msg fence first packet stop ->
Yl b=Yl before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
Ym3 b hp dir 20 24 parts(fun _ ad=>records ad) ->
exists others,Ym3 b hp dir 20 24 parts(fun _ ad=>records ad /\others ad) /\
(forall ad,records ad /\others ad ->area ad 40) /\
Yax0 b(fun ad=>records ad /\others ad)area.
Proof.
intros(top & ps & rs & zs & D & Read & _ & Lists)Past(_ & _ & _ & Write & _)Frame Low Fit Index.
assert(Keep:forall p n,Yea x top dir ps rs zs p n ->
forall a,YA p n a ->memory b a=memory x a).
{ intros p n P a W;destruct(YmL x top dir ps rs zs D p n P)as(L & N & _).
pose proof(proj1(Read p n P))as U.
rewrite(f_equal(fun z=>memory z a)Frame : memory b a=memory before a).
rewrite Write;[exact(Past p n a L N U W)|].
intros i I ->;unfold YA in W;rewrite Yq in W by(pose proof(w2n_lt stop);lia);lia. }
exists rs;split.
- refine(YjEF b x top hp dir parts records ps rs Index _).
destruct D as(_ & _ & _ & _ & Alt & _).
refine(YeoN x(set_memory(memory b)x)top top dir 20 24 3 ps ps rs Alt
(N.le_refl _)eq_refl eq_refl eq_refl(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros p n P;exact(Keep p n(or_introl P)).
- split;[intros ad[_ A];exact(proj2(Read ad 40(or_intror(or_introl(conj A eq_refl)))))|].
pose proof(Yc5Y x b top dir ps rs zs _ Lists Keep)as After.
intros ad[_ A]k;refine(YCT b(YcO area tx)area _ _ _ _(After ad A k)).
intros p n P;exact(proj2 P).
Qed.
End Qc72.

Module Qc73.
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

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import QhX.


Import Qix Qcw4 Qva Qx1 Qa94 Qpv QdU Qem Qd2 QCI QmA Qc4 QbM.

 
Lemma YkBm {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra next:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> YzA ->Prop)
more(others:word 64->Prop)area top:
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
Yo s top ->Ym3 s top dir 20 24 more(fun _ ad=>others ad) ->
Yax0 s others area ->
(forall ps rs zs,YcF s top dir ps rs zs ->extra top ps rs zs ->
next top ps(fun ad=>rs ad /\others ad) (YdW5 zs area)) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns next.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & H & Dir & Rows & Tx & Group & Ready & Sep & Name & Bytes & Low & Live & Apart & Away & Safe & Floor & Bound & Scan & ((Prot & Warm) & E) & IX)Hp Alt Reads Step.
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
set(rs:=fun ad=>records ad /\others ad);set(zs:=YdW5 zones area).
assert(P:forall b k,Ycr parts records zones b k ->Ycr parts rs zs b k).
{ intros b k(Cov & Rec & Z);split;[exact Cov|split].
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q & m & Q & L & U)_].
specialize(Z ad j q m A Q);unfold YS in *;lia. }
assert(Table:forall r,Ytz parts records zones r ->Ytz parts rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,parts,rs,zs,old,fresh,index].
split;[exact Hp|split].
- apply Yg6p.
+ exact(YcAy s top dir parts records zones more others Dir Alt).
+ intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+ destruct Floor as(L & A & Z);split;[exact L|split].
* intros ad[R _];exact(A ad R).
* intros ad j b k[R _] [(q & m & Q & B & U)_];specialize(Z ad j q m R Q);lia.
+ split;[exact Bound|split].
* destruct Scan as(B & X & C & Y & K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
* split;[|exact IX];split;[|exact(Step parts records zones Dir E)].
split;[exact(P _ _ Prot)|].
destruct Warm as(W & warm & Rep & All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A & B);exact(conj A(Table r B)).
Qed.
End Qc73.

Module Qbqa.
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

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import QhX.


Import Qix Qcw4 Qva Qx1 Qa94 Qpv QdU Qem Qd2 QCI QmA Qc4 QbM.


Import Qc72 Qc73 Qlq Qmr Q4F Qyo Q85 QWZ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgIj(x tailfin before b:S)dir area tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns oldX X hp0:
YdE x dir(YcO area tx) ->
(forall p len,Ywc area p len ->area p len) ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yl b=Yl before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
let bytes:=w2n stop-w2n packet in
YdB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
YWB oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
YWB oldX X hp0 hp packet /\
(forall ad,records ad ->area ad 40 \/w2n hp0<=w2n ad) /\
(forall c k,YJH records zones c k ->
YJH(fun ad=>area ad 40) (fun _ _=>area)c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix).
Proof.
intros Read Down Past Pub Frame Low Fit bytes Scan.
pose proof Scan as(_ & hp & parts & records & zones & old & fresh & index & H & (_ & _ & _ & _ & I & _) & _).
destruct(YgIf x tailfin before b dir area tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Read Past Pub Frame Low Fit I)as(others & Alt & Ad & Lists).
refine(YkBm b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ _
parts _ area hp Scan H Alt Lists _).
intros ps rs zs D(Res & ix & Name & Width & Ready & Protected).
split;[exact Res|split;[intros ad[_ A];left;exact(Ad ad A)|split]].
- intros c k(ad & i & [_ A] & _ & Cover);left;exists ad,i;split;[exact(Ad ad A)|exact(Down c k Cover)].
- exists ix;split;[exact Name|split;[exact Width|split;[exact Ready|]]].
intros p len P;destruct(Protected p len P)as(Cov & Rec & Z);split;[exact Cov|split].
+ intros ad[A _];exact(Rec ad A).
+ intros ad j q m[A _] [(r & t & R & L & U)_].
specialize(Z ad j r t A R);unfold YS in *;lia.
Qed.
End Qbqa.

Module QaTo.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Definition Ydqi(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX :=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,
YjJ b bs tx buf arr /\Ybx b msg /\YAj b /\
Yq0 sys b /\named_storage_index_covered b X /\
Ydc b bs tx buf arr msg owns X /\
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
YWB oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) .

Theorem YaUx(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp oldX registry regions:
YhR sys(YcO(YcO(YaJ1 registry regions)tx)) ->
(forall area,YhR sys(YcO area) ->YdE x dir area) ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yl b=Yl before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
Ydqi sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX ->
Ydqj sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX
(YbWb registry regions) (YbWd registry regions).
Proof.
intros Seed At Past Pub Frame Low Size(X & P & W & A & O & C & Work & Scan).
exists X;do 6(split;[assumption|]).
refine(YgIj x tailfin before b dir(YaJ1 registry regions)tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor _ oldX X hp(At _ Seed)_ Past Pub Frame Low Size Scan).
intros p len(q & m & Q & L & U)c k K;specialize(Q c k K);unfold YS in *;lia.
Qed.
End QaTo.

Module Qaj4.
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
Open Scope N_scope.

Import QnS Quo QAQ QpL QIg Qgp Qi4.


Import Qva Qmr QnP QWn QvM QmA Qxe.

 
Lemma YbiE {F}(origin s:state 64 F)hp tab parts records zones bs X registry R packet
(area:word 64->N->Prop):
Yfd X origin s hp registry R packet ->
YiX s hp tab registry R X ->
YcF s hp tab parts records zones ->
YkA registry R records zones ->
YAy s bs X ->
(forall b len,(forall c k,R c k \/ (exists ad r,registry ad r /\YV r c k) ->
YS b len c k) ->area b len) ->
Ybco s hp tab parts records zones(YcO area hp).
Proof.
intros((_ & Sep & _) & _) (_ & _ & Accounts)Dir Private Ind Clear.
pose proof Dir as(H & _ & _ & _ & _ & Lists).
pose proof Lists as[At _ _ _ _ Limit].
assert(Zone:forall b len,YJH records zones b len ->YcO area hp b len).
{ intros b len Z;split.
- destruct Z as(ad & j & A & J);exact(Limit ad j b len A J).
- apply Clear;intros c k K;exact(proj2(Private c k K)b len Z). }
split.
- intros b len Piece;split;[exact(proj2(proj2(YmL s hp tab parts records zones Dir b len Piece)))|].
apply Clear;intros c k K;destruct Piece as[T|[(A & ->)|(ad & j & A & Slot & ->)]].
+ refine(YIf s hp tab _ _ parts b len c k Accounts T _).
destruct K as[P|(ad & r & V & W)];[now left|right;right;exists ad,r;auto].
+ exact(proj1(Private c k K)b A).
+ destruct(Ya2Q s hp parts records zones ad j b Lists A Slot)as(p & n & Q & L & U).
pose proof(proj2(Private c k K)p n(ex_intro _ ad(ex_intro _ j(conj A Q))))as Away.
unfold YS in *;lia.
- split.
+ intros r Name Ready b len B.
destruct(Sep b len(Ind hp r H Ready(or_intror Name)b len B))as(_ & _ & End & Regions & Rows).
split;[exact End|apply Clear];intros c k[P|(ad & v & V & W)].
* exact(Regions c k P).
* exact(proj1(Rows ad v V)c k W).
+ intros ad A k;refine(YCT s(zones ad k)_ ad _ _ _(At ad A k)).
intros b len Z;apply Zone;exists ad,k;auto.
Qed.
End Qaj4.

Module QaJq.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Quo QdJ Qc4 Qx1 Qco QfL Qc9 QfJ Qds Qh6 QaI Qad Qaq QrJ QZ QY QU Qe2 Qxe.

Open Scope N_scope.


Import Qjj Qa94 Qaj4 QZu QaoG QIg Qlq Qmr Q7c Qi4 Qva QWn QpL QnP QvM Qbx QbM QmA Qa4 Qar QN Qac QLT.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YgPo(s t:S)hp top tab segments more records zones registry R X b len:
YiX s hp tab registry R X ->
YcF s hp tab segments records zones ->
Yb0(Yno s hp tab registry R X)s t ->
YRO t top tab 20 24 more b len ->
YRO s hp tab 20 24 segments b len.
Proof.
intros Ac Dir Same Table.
pose proof Dir as(_ & _ & _ & _ & Index & _).
destruct(Ydsg s hp tab segments records Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
assert(Head:YRO s hp tab 20 24 segments tab 88).
{ exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yj t tab off=Yj s tab off).
{ intros off Off;unfold Yj;apply(Same tab 88);[exact(Yg1D s hp tab registry R X segments tab 88 Ac Head)|];unfold YA.
pose proof(YmL s hp tab segments records zones Dir tab 88(or_introl Head))as(_ & _ & Fit).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' & ns' & ord' & pos' & cap' & Layout' & End' & _ & Cap' & _ & Piece).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Layout' as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite(Header 32)in Keys' by lia.
rewrite(Header 40)in Nodes' by lia.
rewrite(Header 48)in Order' by lia.
rewrite(Header 80)in Cap' by lia.
rewrite Keys in Keys';injection Keys' as <-.
rewrite Nodes in Nodes';injection Nodes' as <-.
rewrite Order in Order';injection Order' as <-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
Qed.
End QaJq.

Module QaR7.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Import QaTo QB8 QbW Qcb Q8B.

Lemma Yhbo(sys before b:S)p bs tx arr oldX msg fence first owns:
Yo sys tx ->code sys=Yi ->reached body sys p before ->
Yl b=Yl before ->
YxE sys sys before bs tx arr ->
Ycac sys bs tx arr oldX ->
YZ b bs tx msg fence first owns ->
Yq0 sys b /\ named_storage_index_covered b oldX.
Proof.
intros HP Code Site Frame Through(ix & Name & Size & Ready & Clear & Floor & Covered)
(top & old & fresh & warm & Ptr & _ & _ & _ & F & G & H & I & _).
assert(Dom:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal(fun x=>memaddrs x)Frame)(YbN _ _ _ _ Site)).
assert(Byte:be b=be sys)by exact(eq_trans(f_equal(fun x=>be x)Frame)(YFv _ _ _ _ Site)).
assert(Key:FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix))).
{ change(FLOOKUP(globals(Yl b))(Yae true)=Some(ValWord(Yv ix))).
rewrite Frame;exact(eq_trans(proj1(Ya0J sys before p Code Site))Name). }
assert(Live:Yay b top ix).
{ pose proof Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(Yfr sys b tx top _ _ _(table_lanes ix)_
Contents ltac:(lia)Width eq_refl Dom Byte _)))).
intros c len a Part Cell.
pose proof(proj1(Yc1 sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
split;[exact(YatX sys b tx top ix HP Name Ready Key Live)|].
intros hp q _ Named R;rewrite Key in Named;injection Named as Same.
rewrite <-(Ya6 b top hp ix q(YaO b top ix Live)
(YaO b hp q R)Same);exact Covered.
Qed.
End QaR7.

Module QbUl.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Import QaTo QaR7 Q8B.

Definition Yk2U(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX :=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,
YjJ b bs tx buf arr /\Ybx b msg /\YAj b /\

Ydc b bs tx buf arr msg owns X /\
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
YWB oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) .


 
Theorem YkJU(sys before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:
Yo sys tx ->code sys=Yi ->reached body sys p before ->
Yl b=Yl before ->
YxE sys sys before bs tx arr ->
Ycac sys bs tx arr oldX ->w2n tx<=w2n packet ->
Yk2U b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
Ydqi sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP Code Site Frame Through Saved Low(X & P & W & A & Work & Scan).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(Yhbo sys before b p bs tx arr oldX msg fence first owns HP Code Site Frame Through Saved(proj1 Scan))
as(Origin & Covered).
set(Y:=fun c k=> X c k \/exists h ix,Yo b h /\
FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yay b h ix /\YV ix c k).
exists Y;refine(conj P(conj W(conj A(conj Origin(conj _(conj _ _)))))).
- intros h ix H N R c k Part;right;exists h,ix;auto.
- destruct Work as((Block & Mark) & Buf & Prefix & Index & Look).
refine(conj(conj(or_introl Block)_)(conj(or_introl Buf)(conj(or_introl Prefix)(conj _ _)))).
+ intros h r H R Name c k Part;left;exact(Mark h r H R Name c k Part).
+ intros h r H R Name c k Part;left;exact(Index h r H R Name c k Part).
+ intros h old fresh warm H Bl Tr Msg Group a Cell.
destruct(Look h old fresh warm H Bl Tr Msg Group a Cell)as(c & k & J & Word).
exists c,k;exact(conj(or_introl J)Word).
- destruct Scan as(Runtime & top & parts & records & zones & old & fresh & index & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & Q & T & U &
(Heat & Reserve & Named) & IX).
split;[exact Runtime|exists top,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[refine(conj Heat(conj _ Named))|exact IX].
intros c k[Part|(h & ix & Ptr & Name & Ready & Part)];[exact(Reserve c k Part)|].
pose proof(Covered h ix Ptr Name Ready c k Part)as Old.
destruct(Origin h ix Ptr Name Ready)as(h0 & Start & _ & Base & _ & Wide & Live).
unfold Yo in HP,Start,H,Ptr;rewrite HP in Start;injection Start as <-.
rewrite H in Ptr;injection Ptr as <-.
pose proof(YgU sys tx _ _ _ _ Live Base Wide c k Part)as(Beg & Size & End).
split;[exact Beg|split;[exact Size|split;[exact(proj2(Yc1 b top ix c k Ready Part))|]]].
split;[left;lia|right;exists c,k;auto using N.le_refl].
Qed.
End QbUl.

Module QbUm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QdV Qem QT QNj QU QQ QD2 QDw QqJ QdM QN QPz Qar Qaz Qi4 Qad Qeu Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QmF QaR QwS Qxh QYY Qix QbM QCo QAk QwY Qahu QbW QaR7 QZu.

 
Lemma Yki4(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ix:
YdB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
88<=w2n bs ->account_snapshot sys b bs tx ->YbT b tx ->
target_clear sys bs tx arr ix ->w2n arr+128<=w2n(Yv ix) ->
Yat(fun p len=>p=buf /\len=64)ix ->
(forall h q,Yo b h ->FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv q)) ->
Yay b h q ->q=ix) ->
YjJ b bs tx buf arr.
Proof.
intros(_ & top & os & rs & zs & old0 & fresh0 & index & Ptr & _ & Rows & _ & _ & Strong & _)
Small Snap Fields(Span & _ & _ & Block)Low Buf Unique hp old fresh q H Bl Tr Ready Name R.
specialize(Unique hp q H Name R);subst q.
refine(conj Low(conj _ Buf)).
intros p len c k[(-> & ->)|[(-> & ->)|(r & I & Part)]]Seg.
- left;specialize(Span c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
- right;specialize(Span c k Seg);lia.
- apply in_app_or in I as[J|J].
+ assert(Old:forall r,List.In r old0 ->Yay b top r)
by(intros a A;exact(Strong a(in_or_app _ _ _(or_introl A))(or_introl A))).
pose proof(Yg8 b hp top bs _ _ _ Bl Rows
(fun a A=>Ready a(in_or_app _ _ _(or_introl A)))
(fun a A=>YaO b top a(Old a A)))as Eq;subst old.
exact(Block b Snap top old0 Rows Old r J p len c k Part Seg).
+ destruct(YajF _ _ _ _ Tr J)as(spec & Member & (_ & Slot) & _).
pose proof(Fields spec(Yv r)Member Slot).
pose proof(Ytj b hp r p len
(Ready r(in_or_app _ _ _(or_intror J)))Part).
specialize(Span c k Seg);right;lia.
Qed.
End QbUm.

Module QaND.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Quo QdJ Qc4 Qx1 Qco QfL Qc9 QfJ Qds Qh6 QaI Qad Qaq QrJ QZ QY QU Qe2 Qxe.

Open Scope N_scope.


Import Qjj Qa94 Qaj4 QZu QaoG QIg Qlq Qmr Q7c Qi4 Qva QWn QpL QnP QvM Qbx QbM QmA Qa4 Qar QN Qac QLT.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaJq QCI Qpv Qd2 Qbzi QCo.

Definition Yap3 ix(b:word 64)len :=
forall c k,YV ix c k ->YS b len c k.

 
End QaND.

Module QbK5.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Import QbW Qcb QcU QhX Qva QaND Qah QCo QB8.

 
Theorem Ykkx(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first owns area:
code sys=Yi ->reached body sys p before ->reached body sys site x ->
Ybr x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YdE x dir(YcO area tx) ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yl b=Yl before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
forall hp ac,Yo b hp ->FLOOKUP(globals b)(Yae false)=Some(ValWord(Yv ac)) ->
Yay b hp ac ->forall c k,YV ac c k ->area c k.
Proof.
intros C At Visit(_ & h & parts & records & zones & old & fresh & index & H & _ & _ & _ & _ & _ & _ & N & _ & _ & R & _)
(top & ps & rs & zs & (Ptr & _) & _ & Read & _)Past(_ & _ & _ & Write & _)Frame Low Fit hp ac HP Name Ready.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct system_account_index_name as(Closed & Check).
assert(Key:FLOOKUP(globals b)(Yae false)=FLOOKUP(globals x)(Yae false)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals b=globals before).
exact(eq_trans(proj2(Yam _ _ Closed _ _ _ _ C Check At))
(eq_sym(proj2(Yam _ _ Closed _ _ _ _ C Check Visit)))). }
rewrite Key,N in Name;injection Name as Same.
specialize(Read index N R).
assert(Word:forall i,i<=80 ->Yj b(Yv index)i=Yj x(Yv index)i).
{ intros i Bound;unfold Yj.
assert(Seg:YV index(Yv index)88)by(left;auto).
pose proof(proj1(Read _ _ Seg))as End.
pose proof(proj1 R)as Base;change(2701131776<=w2n(Yv index))in Base.
rewrite(f_equal(fun z=>memory z((Yv index+n2w i)%w))Frame :
memory b((Yv index+n2w i)%w)=memory before((Yv index+n2w i)%w)).
rewrite Write.
- apply(Past(Yv index)88 _ ltac:(lia)ltac:(lia)End).
unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia. }
assert(Eq:YAQ b(Yv index)=index).
{ rewrite <-(Yqh x h index(YaO x h index R))at 2.
unfold YAQ,YMC;now rewrite !Word by lia. }
rewrite Same,(Yqh b hp ac(YaO b hp ac Ready))in Eq;subst ac.
intros c k Sg;exact(proj2(Read c k Sg)).
Qed.
End QbK5.

Module QaVA.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Import QaTo QaR7 Q8B.

Import QbUl QbUm QaND QbK5 QcU QbW Qcb.

Definition Yg1S(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp0 oldX :=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
exists X,
Ybx b msg /\
Ydc b bs tx buf arr msg owns X /\
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
YWB oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) .



Theorem YikF(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:
Yo sys tx ->code sys=Yi ->reached body sys p before ->reached body sys site x ->
Yl b=Yl before ->
YxE sys sys before bs tx arr ->
Ycac sys bs tx arr oldX ->
88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
Ybr x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
account_snapshot sys b bs tx ->YbT b tx ->
(forall area,YhR sys(YcO area) ->YdE x dir area) ->
(forall ix,FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys tx ix ->Yat(fun c len=>c=buf /\len=64)ix /\
YhR sys(YcO(YcO(Yap3 ix)tx))) ->
Yg1S b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
Ydqi sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index(X & Warm & Work & Scan).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
refine(YkJU sys before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
HP C At Frame Through Saved Low _).
pose proof(proj1(Yhbo sys before b p bs tx arr oldX msg fence first owns HP C At Frame Through Saved(proj1 Scan)))as Origin.
destruct Saved as(ix & Name & Size & R & Clear & Floor & _).
destruct(Index ix Name R)as(Buf & Seed).
assert(Unique:forall h q,Yo b h ->FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv q)) ->
Yay b h q ->q=ix).
{ intros h q Ptr Key Live;destruct(Origin h q Ptr Key Live)as(top & _ & N & I).
rewrite Name in N;injection N as Same.
exact(Ya6 sys top tx q ix(YaO sys top q I)
(YaO sys tx ix R)(eq_sym Same)). }
exists X;refine(conj _(conj Warm(conj _(conj Work Scan)))).
- exact(Yki4 sys b bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ ix
Scan Small Snap Fields Clear Floor Buf Unique).
- intros h ac st Ptr Ac St Live Ready.
specialize(Unique h st Ptr St Ready);subst st.
intros c k d len Part Seg.
exact(Ykkx sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
ext(Yap3 ix)C At Visit Reg(Reads _ Seed)Past Publish Frame Low Fit h ac Ptr Ac Live c k Part d len Seg).
Qed.
End QaVA.

Module Qa2a.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Import QaND QbK5 QaR7 Qahu Q0S QMP QYY Q7c QbW Qcb.

 
End Qa2a.

Module QdIV.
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

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QTK Qagt Quo QajD QzI QlH QUj.
Import Qe2 Qc9 Qx1 Qg7 Q2K Qda Qdp.
Import Qar QaND Qa4 Qh6.

Lemma Yi89 {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)ix:
(forall p n,YRO s hp tab size stride parts p n ->Yap3 ix p n) ->
Ym3 s hp tab size stride parts(fun _ p=>records p) ->
Ym3 s hp tab size stride(fun c k=>parts c k \/YV ix c k)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->
Yvl parts tab stride ks ns ord cap ->Yvl(fun c k=>parts c k \/YV ix c k)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|Part];[exact(Apart q n Q)|].
assert(Flip:forall p m,Ytq tab ks ns ord cap stride p m ->YS q n p m).
{ intros p m Piece;destruct(Ceiling p m(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap
(conj Layout(conj End(conj Min(conj Installed(conj Apart Piece))))))))))q n Part);[now right|now left]. }
unfold Ynz;repeat split;apply Flip;unfold Ytq;auto 8. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.


Lemma YiuY {F}(s:state 64 F)hp tab parts records zones ix:
YcF s hp tab parts records zones ->
Yay s hp ix ->
(forall p n,YRO s hp tab 20 24 parts p n ->Yap3 ix p n) ->
YcF s hp tab(fun c k=>parts c k \/YV ix c k)records zones.
Proof.
intros(H & Name & Base & Bounds & Index & Lists) (Lo & _ & Wide & Live)Reads.
split;[exact H|split;[exact Name|split;[exact Base|split]]].
- intros q n[Q|Part];[exact(Bounds q n Q)|].
exact(YgU s hp _ _ _ _ Live Lo Wide q n Part).
- split;[exact(Yi89 s hp tab 20 24 parts records ix Reads Index)|].
refine(YaF2 s s hp hp parts _ records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
+ intros q n Q;exact(proj2(proj2(Bounds q n Q))).
+ intros q n x Q Cell;reflexivity.
Qed.
End QdIV.

Module QdIW.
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

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import QhX.


Import Qix Qcw4 Qva Qx1 Qa94 Qpv QdU Qem Qd2 QCI QmA Qc4 QbM.

Import QaND QdIV Quo.
Lemma YkCB {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 -> Prop)more(others:word 64->Prop)top ix:
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp _ _ _=>extra hp) ->
Yo s top ->Ym3 s top dir 20 24 more(fun _ ad=>others ad) ->
Yax0 s others(Yap3 ix) ->
(forall ad,others ad ->Yap3 ix ad 40) ->
(forall ps c k,YRO s top dir 20 24 ps c k ->Yap3 ix c k) ->
Yay s top ix ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>extra hp /\Yq3 s hp parts records zones ix).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & H & Dir & Rows & Tx & Group & Ready & Sep & Name & Bytes & Low & Live & Apart & Away & Safe & Floor & Bound & Scan & ((Prot & Warm) & E) & IX)Hp Alt Reads Ad Pieces At.
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
set(area:=Yap3 ix);set(extended:=fun p k=>parts p k \/YV ix p k).
set(rs:=fun ad=>records ad /\others ad);set(zs:=YdW5 zones area).
assert(P:forall b k,Ycr parts records zones b k ->Ycr extended rs zs b k).
{ intros b k(Cov & Rec & Z);split;[|split].
- destruct Cov as(p & n0 & Q & Low0 & High);exists p,n0;exact(conj(or_introl Q)(conj Low0 High)).
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q & m & Q & L & U)_].
specialize(Z ad j q m A Q);unfold YS in *;lia. }
assert(Table:forall r,Ytz parts records zones r ->Ytz extended rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,extended,rs,zs,old,fresh,index].
split;[exact Hp|split].
- refine(YiuY s top dir parts rs zs ix _ At(Pieces parts));apply Yg6p.
+ exact(YcAy s top dir parts records zones more others Dir Alt).
+ intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+ destruct Floor as(L & A & Z);split;[exact L|split].
* intros ad[R _];exact(A ad R).
* intros ad j b k[R _] [(q & m & Q & B & U)_];specialize(Z ad j q m R Q);lia.
+ split;[exact Bound|split].
* destruct Scan as(B & X & C & Y & K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
* split;[|exact IX];split.
2:{ refine(conj E(conj At _)).
intros c len Seg;split;[exists c,len;split;[now right|lia]|split].
- intros ad[_ A];exact(Ad ad A c len Seg).
- intros ad j p k _[_(q & m & Q & L & U)].
specialize(Q c len Seg);unfold YS in *;lia. }
split;[exact(P _ _ Prot)|].
destruct Warm as(W & warm & Rep & All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A & B);exact(conj A(Table r B)).
Qed.
End QdIW.

Module QbK6.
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

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import QhX.


Import Qix Qcw4 Qva Qx1 Qa94 Qpv QdU Qem Qd2 QCI QmA Qc4 QbM.


Import Qc72 Qc73 Qlq Qmr Q4F Qyo Q85 QWZ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaND QdIW Qjj Quo QdJ.

Theorem YgQw(x tailfin before b:S)dir ix tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns(extra:word 64->Prop):
YdE x dir(YcO(Yap3 ix)tx) ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yl b=Yl before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
(forall h,Yo b h ->Yay b h ix) ->
let bytes:=w2n stop-w2n packet in
YdB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp _ _ _=>extra hp) ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>extra hp /\Yq3 b hp parts records zones ix).
Proof.
intros Area Past Pub Frame Low Fit Ready bytes Scan.
pose proof Scan as(_ & hp & parts & records & zones & old & fresh & index & H & (_ & _ & _ & _ & I & _) & _).
destruct(YgIf x tailfin before b dir(Yap3 ix)tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Area Past Pub Frame Low Fit I)as(others & Alt & Ad & Lists).
refine(YkCB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra
parts _ hp ix Scan H Alt Lists Ad _(Ready hp H)).
intros more c k Piece.
destruct Area as(top & ps & rs & zs & D & Read & _).
destruct Pub as(_ & _ & _ & Write & _).
assert(Keep:forall p n,Yea x top dir ps rs zs p n ->
forall a,YA p n a ->memory b a=memory x a).
{ intros p width P a W;destruct(YmL x top dir ps rs zs D p width P)as(L & N & _).
pose proof(proj1(Read p width P))as U.
rewrite(f_equal(fun z=>memory z a)Frame : memory b a=memory before a).
rewrite Write;[exact(Past p width a L N U W)|].
intros i Off ->;unfold YA in W;rewrite Yq in W by(pose proof(w2n_lt stop);lia);lia. }
exact(proj2(Read c k(YvN x b top hp dir ps more rs zs D Keep c k(or_introl Piece)))).
Qed.
End QbK6.

Module QaWl.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QPO QYS QqJ Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Import QaTo QaR7 Q8B.

Import QbUl QbUm QaND QbK5 QcU QbW Qcb.

Import QaVA QbK6 Qbp8 Qye QHk QUW Qgp QhX Qbpj Qes QB8.

Definition YeGz(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX :=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ybx b msg /\
Ybr b bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\
exists X,Ydc b bs tx buf arr msg owns X /\
forall top,Yo b top ->YWB oldX X hp0 top packet.

Theorem YkCx(sys x tailfin before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:
code sys=Yi ->reached body sys p before ->Yl b=Yl before ->
YxE sys sys before bs tx arr ->
Ycac sys bs tx arr oldX ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 before dir tx ->
(forall area,YhR sys(YcO area) ->YdE x dir area) ->
(forall ix,FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys tx ix ->Yat(fun c len=>c=buf /\len=64)ix /\
YhR sys(YcO(YcO(Yap3 ix)tx))) ->
YeGz b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
Yg1S b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros Code Site Frame Through(ix & Name & Size & Ready & Clear & Floor & Covered)
Room Fit Past Pub Limits Steps Seed(Warm & (Tables & Packet) & X & Work & Reserve).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(bytes:=w2n stop-w2n packet).
pose proof Tables as(top & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fm & After & Bound & _).
destruct(Yf7V before b dir tx Frame Limits)as(Reads & h & ps & rs & zs & D & End).
pose proof(YbH0 b bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:YPh b dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j q len R Z;specialize(End ad j q len R Z);pose proof(w2n_lt q);unfold YS in *;lia. }
destruct(YdQV b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
Tables(or_intror(conj eq_refl eq_refl))ltac:(lia)
(YeyA b bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)
(proj1 Warm)(proj2 Warm))
as(Rt & hp & parts & records & zones & old & fresh & index & H & B & C & T & E & F1 & G & I & J & K & L & M & N1 & O & Q & U & V & Heat & IX).
assert(Key:FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix))).
{ change(FLOOKUP(globals(Yl b))(Yae true)=Some(ValWord(Yv ix))).
rewrite Frame;exact(eq_trans(proj1(Ya0J sys before p Code Site))Name). }
assert(Live:forall u,Yo b u ->Yay b u ix).
{ intros u Eq;unfold Yo in Eq;rewrite Ptr in Eq;injection Eq as <-.
pose proof Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(Yfr sys b tx top _ _ _(table_lanes ix)_
Contents ltac:(lia)Width eq_refl(eq_trans(f_equal(fun z=>memaddrs z)Frame)(YbN _ _ _ _ Site))
(eq_trans(f_equal(fun z=>be z)Frame)(YFv _ _ _ _ Site))_)))).
intros c len a Part Cell;pose proof(proj1(Yc1 sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
assert(Scan:YdB b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun u _ _ _=>YWB oldX X hp0 u packet)).
{ split;[exact Rt|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);exact(conj(conj Heat(Reserve hp H))IX). }
destruct(YgQw x tailfin before b dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns
(fun u=>YWB oldX X hp0 u packet) (Steps _(proj2(Seed ix Name Ready)))Past Pub Frame ltac:(lia)Fit Live Scan)
as(_ & u & parts' & records' & zones' & old' & fresh' & index' & H' & B' & C' & T' & E' & F1' & G' & I' & J' & K' & L' & M' & N1' & O' & Q' & U' & V' & (Heat' & Res & Cat) & IX').
exists X;refine(conj Warm(conj Work(conj Rt _))).
exists u,parts',records',zones',old',fresh',index'.
do 17(split;[assumption|]);split;[refine(conj Heat'(conj Res _))|exact IX'].
exists ix;auto.
Qed.
End QaWl.

Module QbuU.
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

Import QcH Qbb QtA Qa9 QZU QuY QLT QdM QN Qar Qa4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import QqJ QgA Qaq Qi4 Qaz.

Import QPO QIg Q3V QaR QaG.

Lemma Yk2W(sys:S)bs tx arr P:
w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->
YXg sys bs tx arr P ->
forall p n a,P p n ->YA p n a ->
exists q c k,target_clear sys bs tx arr q /\YV q c k /\YA c k a.
Proof.
intros Floor Key(Bounds & Buffer & (w & prev & Cache & Gap) & Rows)p n a Piece W.
destruct(Yg2j P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)
as(q & Cover & c & k & Seg & Cell).
assert(Limits:forall b len,YV q b len ->
w2n arr+128<=w2n b /\24<=len /\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size & d & m & D & L & R).
specialize(Bounds d m D);lia. }
exists q,c,k;refine(conj _(conj Seg Cell)).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yc5;specialize(Limits d m Part);lia.
- split.
+ exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Gap b len e l B E);unfold YS in *;lia.
+ intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YS in *;lia.
Qed.

Theorem YeTj(sys s:S)bs tx arr P msg fence first owns:
w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->
YXg sys bs tx arr P ->
YZ s bs tx msg fence first(YAP sys bs tx arr owns) ->
YZ s bs tx msg fence first P.
Proof.
intros Low Key Clear(hp & old & fresh & warm & Ptr & A & Cap & Bl & Tx & Fm & After & Bound & B & T & O & F & W & Group & Nd & _).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Nd|intros p n Part;pose proof(proj1 Clear p n Part)as Span;lia]].
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Sep);split;[exact Ready|].
intros p n c k Part Seg.
pose proof(proj1 Clear p n Part)as Span.
assert(Positive:0<k).
{ destruct Ready as(_ & _ & Stride & _).
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];nia. }
apply YfIF;[lia|exact Positive|].
intros a Cell.
destruct(Yk2W sys bs tx arr P Low Key Clear p n a Part Cell)as(q & d & m & Good & Piece & Inside).
specialize(Sep d m c k(or_intror(ex_intro _ q(conj Good Piece)))Seg).
unfold YA in Inside;unfold YS in *;lia.
Qed.
End QbuU.

Module QbK7.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import QbuU QaG QaT Qb9 QmF QDZ QbW Qcb Qbn QWn Qawp.

 
Definition available(P:word 64->N->Prop) (packet hp:word 64) (b:word 64)n:=
88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\YS b n packet 96 /\YAC P b n.

Theorem YkXl(s:S)bs tx msg fence first owns P(packet hp:word 64)bytes:
YZ s bs tx msg fence first owns ->
YZ s bs tx msg fence first P ->
owns packet bytes ->96<=bytes ->Yo s hp ->
(forall r,List.In r[bs;tx;msg] ->forall n,(r=bs /\n=80) \/ (r=tx /\n=72) \/ (r=msg /\n=176) ->
available P packet hp r n) ->
Yje s bs tx msg owns(available P packet hp) /\
(forall top r,Yo s top ->Ybb s top r ->
Yj s tx 40=Word(Yv r) \/Yj s bs 72=Word(Yv r) ->
forall c k,YV r c k ->available P packet hp c k).
Proof.
intros R Q Packet Size Ptr Cells.
destruct(YhY s bs tx msg fence first owns P R Q)
as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as ->.
assert(Cover:forall r,List.In r((os++fs)++ws) ->forall c k,YV r c k ->available P packet hp c k).
{ intros r I c k Part;destruct(proj1 G r I)as(Live & Apart).
destruct(YHH s hp r c k Live Part)as(A & W & E).
pose proof(proj1 Live)as Lo;change(2701131776<=w2n(Yv r))in Lo.
unfold available;split;[lia|split;[exact W|split;[exact E|split]]].
- specialize(Apart packet bytes c k(or_introl Packet)Part);unfold YS in *;lia.
- intros p n Z;destruct(Apart p n c k(or_intror Z)Part);[now right|now left]. }
split.
- intros top old fresh warm P0 L1 L2 L3 Gr a Cell.
assert(E1:old=os).
{ apply(Yg8 s top hp bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yg8 s top hp tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yg8 s top hp msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm.
destruct Cell as[C|[C|[C|(r & c & k & J & Seg & C)]]].
+ exists bs,80;exact(conj(Cells bs ltac:(cbn;auto)80 ltac:(auto))C).
+ exists tx,72;exact(conj(Cells tx ltac:(cbn;auto)72 ltac:(auto))C).
+ exists msg,176;exact(conj(Cells msg ltac:(cbn;auto)176 ltac:(auto))C).
+ exists c,k;exact(conj(Cover r J c k Seg)C).
- intros top r Ht Ready[Tx|Block].
+ destruct(Yz6 _ _ _ Tr(Build_record_table 40 52 56 8)ltac:(cbn;auto 8))
as(q & I & (_ & Slot) & _).
change(Yj s tx 40=Word(Yv q))in Slot;rewrite Tx in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;exact I).
rewrite(Ya6 s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
+ destruct(Yz6 _ _ _ Bl YaC ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Slot) & _).
change(Yj s bs 72=Word(Yv q))in Slot;rewrite Block in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact I).
rewrite(Ya6 s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
Qed.
End QbK7.

Module QbPW.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import QbuU QaG QaT Qb9 QmF QDZ QbW Qcb Qbn QWn Qawp.


Import QbK7.

Theorem Yg1k(s:S)bs tx msg fence first owns P(packet hp buf arr old:word 64)bytes:
YZ s bs tx msg fence first owns ->
YZ s bs tx msg fence first P ->
owns packet bytes ->96<=bytes ->Yo s hp ->
88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
88<=w2n buf ->w2n buf+64<=w2n tx ->YAC P buf 64 ->
(forall c len,P c len ->w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx) ->
(forall top r,Yo s top ->Yay s top r ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->
forall b len,YV r b len ->available P packet hp b len) ->
Ydc s bs tx buf arr msg owns(available P packet hp) /\
forall top,Yo s top ->YWB(YAC P) (available P packet hp)old top packet.
Proof.
intros R Q Own Size Ptr Lo BsKey Key Arr Room Buf End Keep Band Named.
pose proof R as(h & _ & _ & _ & H & _ & _ & Bt & Tf & Fm & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Cap:w2n packet+bytes<=w2n hp).
{ destruct R as(y & os & fs & ws & Y & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Y;rewrite Ptr in Y;injection Y as <-;exact(proj2(proj2(Bounds packet bytes Own))). }
assert(Prefix:forall(b:word 64)n,88<=w2n b ->24<=n ->w2n b+n<=w2n arr+128 ->
available P packet hp b n).
{ intros b n L W E;unfold available,YS;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(A & _);left;lia. }
assert(Suffix:forall(b:word 64)n,w2n tx<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
available P packet hp b n).
{ intros b n L W E;unfold available,YS;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(_ & _ & A);right;lia. }
destruct(YkXl s bs tx msg fence first owns P packet hp bytes R Q Own Size Ptr
ltac:(intros b _ n[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply Prefix|apply Suffix|apply Suffix];lia))
as(Look & Tables).
split.
- unfold Ydc;split.
+ split;[apply Prefix;lia|intros top r Ht Ready Hit;exact(Tables top r Ht Ready(or_introl Hit))].
+ split;[unfold available,YS;repeat split;try lia;try(left;lia);exact Keep|].
split;[apply Prefix;change(w2n(n2w 88:word 64))with 88;lia|].
split;[|exact Look].
intros top r Ht Ready[Hit|Name].
* exact(Tables top r Ht(YaO s top r Ready) (or_intror Hit)).
* exact(Named top r Ht Ready Name).
- intros top T;unfold Yo in T;rewrite Ptr in T;injection T as <-.
intros b n(L & W & E & Sep & Safe);refine(conj L(conj W(conj E(conj Sep _)))).
right;exists b,n;repeat split;try lia;exact Safe.
Qed.
End QbPW.

Module QaQM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qas QbC QqH QhX QdL QlT Qyn Qa5D QEJ Qac Qye Qbp8 QaR Qar QrX QHF Qad QauJ QF9.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbuU Q3V QPO Qyo Qb9 QcU Qaz.

Lemma YaQv(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ybr x bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YAP sys bs tx arr owns)packet(w2n stop-w2n packet) ->
Yb1 x tailfin bs tx msg fence first ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yl b=Yl before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->
YXg sys bs tx arr P ->
YZ b bs tx msg fence first owns /\
YZ b bs tx msg fence first P.
Proof.
intros owns(R & _)Pass(Tables & Db & Bb & Keep & Keys)Frame Msg Len Low Key Clear.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & BL & TL & MF & _).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
set(ext:=YAP sys bs tx arr owns).
pose proof(YaxA tailfin before bs tx msg fence first ext packet(w2n stop-w2n packet)
(Pass ext R) (or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Msg Fit
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
pose proof(Yui before b bs tx msg fence first ext Frame Eb)as Final.
split;[|exact(YeTj sys b bs tx arr P msg fence first owns Low Key Clear Final)].
destruct Final as(h & old & fresh & warm & Ptr & A & Cap & B & T & F & M & End & Bs & Ts & Bl & Tr & W & (Group & Apart) & Nd & Bounds).
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Apart]|split;[exact Nd|intros c k J;exact(Bounds c k(or_introl J))]].
intros r I;destruct(Group r I)as(Live & Sep);split;[exact Live|].
intros c k p len J;exact(Sep c k p len(or_introl J)).
Qed.
End QaQM.

Module Qcmf.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QYS Qaz.

Import QaoG Qbqa Qlq Qmr Q4F Qyo QmA.

Import QaTo QaR7 Q8B.

Import QbUl QbUm QaND QcU QbW Qcb.

Import QaVA QbK6 Qbp8 Qye QHk QUW Qgp QhX Qbpj QB8.


Import QbK7 QbPW QbuU QaWl QaQM QbZr QaRd QaJq QayU QqJ QPO Q7N QbK5 Qa4 Qes Qb9 QCo Q3V QYY Qva.
End Qcmf.

Module Qa2b.
Import Q3d QYJ.
Import Qaf7.
Import QLg.
Import Qgp Qyn.
Import QBG.
Import Q46.
Import QqJ Qaz.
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


Import QaAG QaAH QaGi QaEl Q85 Qc4 Quo Qix QvM Qxh QsV Qpv.

Import QIg QaRl.

Import Qrk Qah Qew QxM Q7v Qbl Qac.

Import Q7e QZu QYS Qaz.

Import QaoG Qbqa Qlq Qmr Qyo QmA.

Import QaTo QaR7 Q8B.

Import QbUl QbUm QaND QcU QbW Qcb.

Import QaVA QbK6 Qbp8 Qye QHk QUW Qgp QhX Qbpj QB8.


Import QbK7 QbPW QbuU QaWl QaQM QbZr QaRd QaJq QayU QqJ QPO Q7N QbK5 Qa4 Qes Qb9 Q3V QYY Qva.


Import Qo7 QhW Qb7 Qn2 QqZ QtA QgA QCo QLT Q7r QUD Q4F.

 
End Qa2b.

Module Qa3p.
Import QwV.
Import QwJ.
Import QwG.
Import QwE.
Import Qmk.
Import QYS QYJ.
Import QaAG.
Import Qgp QlH.
Import QahN.
Import QBG.
Import Qa18 Q7N QafE Qlq Qmr Qix Qyn.
Import Qeu QaE1 QaO.
Import Qa3o.
Import Q4F.
Import Qa5 Q3V QaR QiS Qdp QkL Qlv QbE Qb9.
Import QqJ Qi4 Qar.
Import QaXd.
Import QaVz.
Import QafF.
Import Qafl.
Import Qafa QaeB Qab.
Import QaqX QdM Qyo.
Import QY Qx6 QhO.
Import QuY.
Import Qahu QZl.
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
Import Qcb QNj Q7Z QaGE Q6h QaA QcH Qn8 Qb2 QbM Qew Qas Qcj QT QU QdI Qb7 Qdh Qau QbC Qan QZ Qbj QaE Qaj QaN Qej Qvv QET Qb4 QQ QbZ QaQ Qa6 Qcs Qcy QQA Qai QcO QeG Qaf QJ Qac Qqh QeW QaT1 Qa1p Q7r QLg QOa QD3 Q8B QmO QAS Qec QkL Qlr Qlv QcU QcP Qcx Qcl Qft QcY Qaa QN Qaq Qar QG Qbh Qaz QaeJ Qrk QUZ QfG Qcg Qapv QbJ Qad Qlz QcC Qsw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Import QVX.
Import QaoG QIg QPO QZu Qta QqZ QgK QAt Qb9.

Import QaJq QaVA Qa2a Qahu Qc6.

Import QaWl QaR7 QaND QaTo QqJ Qxh Q8B Qlq Qmr Qye Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YaUy(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:
Yo sys tx ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p before ->reached(Yh guestFn_process_unchecked_system_transaction)sys site x ->
Yl b=Yl before ->
YxE sys sys before bs tx arr ->
Ycac sys bs tx arr oldX ->
88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
Ybr x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->
YIH x tailfin tx ->
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
account_snapshot sys b bs tx ->YbT b tx ->
(forall area,YhR sys(YcO area) ->YdE x dir area) ->
(forall ix,FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys tx ix ->Yat(fun c len=>c=buf /\len=64)ix /\
YhR sys(YcO(YcO(Yap3 ix)tx))) ->
Yo1 before dir tx ->w2n msg+176<=w2n packet ->
YeGz b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
Ydqi sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index Limits Room Rest.
exact(YikF sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ext
HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index
(YkCx sys x tailfin before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
C At Frame Through Saved Room Fit Past Publish Limits Reads Index Rest)).
Qed.

Import Qcmf Qa2b QlT QhX QIg QaQM Qic.
End Qa3p.

Module Qaf8.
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

 
Definition Yamf(bs arr:word 64) (item:table_instance) :=
forall b len,YV item b len ->
w2n b+len<=w2n bs \/ w2n arr+128<=w2n b.

Lemma YgZX(start s:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item owns:
Yba start world ->Yb7 s world bs ->
YaA s world item ->Yamf bs arr item ->
YZ s bs tx msg fence first owns ->
(forall b len,YV item b len ->w2n arr+128<=w2n b ->owns b len) ->
YdZ start s bs arr.
Proof.
intros Work Placed(h & Ptr & _ & _ & _ & Cache)Gap
(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Group & _)Own.
exists h,world,item;refine(conj Ptr(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Gap b len Seg)as[Low|Late];[now left|right;split;[exact Late|]].
intros top xs Bind Ready r I c k Sg.
assert(Old:forall q,List.In q old ->List.In q((old++fresh)++warm)).
{ intros q J;apply in_or_app;left;apply in_or_app;now left. }
assert(E:xs=old).
{ refine(Yg8 s top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaO s top q(Ready q Iq)).
- intros q Iq;exact(proj1(proj1 Group q(Old q Iq))). }
subst xs;exact(proj2(proj1 Group r(Old r I))b len c k(Own b len Seg Late)Sg).
Qed.


Import Qos Qah Qa2 QU Ql8 ProtectedGlobal QalP QQ QY QdL Qan.
Import pan_commonProps.

Lemma Ye01 key:
(key=strlit "ws" \/ key=strlit "heap_ptr") ->
call_global_check key(preserves_key key 5)Yku=true.
Proof. intros[-> | ->];vm_compute;reflexivity. Qed.

 
Theorem YlSk(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet rv:
mapped s ->Ya s(strlit "out")packet ->
w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
Yba start world ->Yb7 s world bs ->
YaA s world item ->Yamf bs arr item ->
(forall b len,YV item b len ->w2n arr+128<=w2n b ->
YS b len packet 96 /\owns b len) ->
YZ t bs tx msg fence first owns ->
evaluate(Yku,s)=(Some(panSem.Return rv),t) ->
YdZ start t bs arr.
Proof.
intros M Out Before End Work Place(hp & Ptr & A & Cap & Low & Cache)Gap Apart Tables Run.
assert(Keys:forall k,k=strlit "ws" \/ k=strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbD k _(Ybw k 5)Yku(Ye01 k K)s t _(proj1 M)Run). }
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ intros a Bound;refine(YafY s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in * by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
refine(YgZX start t bs arr tx msg fence first world item owns Work _ _ Gap Tables
(fun b len Seg Late=>proj2(Apart b len Seg Late))).
- exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists hp;split;[unfold Yo;rewrite Keys by auto;exact Ptr|].
refine(conj A(conj Cap(conj Low(Yh4 s t hp hp world item Cache(N.le_refl _) (Keys _(or_introl eq_refl))Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YA in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YS in Sep;lia.
Qed.
End Qaf8.

Module QaHc.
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

Theorem YgGZ(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet bytes rv:
mapped s ->Ya s(strlit "out")packet ->
w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->
Yba start world ->Yb7 s world bs ->
YaA s world item ->Yamf bs arr item ->
(forall b len,YV item b len ->w2n arr+128<=w2n b ->
YS b len packet 96 /\owns b len) ->
YZ s bs tx msg fence first owns ->
evaluate(Yku,s)=(Some(panSem.Return rv),t) ->
YdZ start t bs arr.
Proof.
intros M Out Room Owned End Work Place Live Gap Apart Tables Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 5)Yku(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
pose proof(w2n_lt hp)as Limit.
refine(YlSk start s t bs arr tx msg fence first world item owns packet rv
M Out ltac:(lia)ltac:(lia)Work Place Live Gap Apart _ Run).
refine(YbxO s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High)Room Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;refine(YafY s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in * by lia;lia.
Qed.
End QaHc.

Module QZv.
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
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QsX QPD QlL QpZ.

Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk.

Import QVK Qxi.

Import Q1t QkM QeK Qah ProtectedGlobal Qbw QvY QiK Qd4 Qat.
Import extra.
Import QjH QKz QYR Qag QQ Qao Qbe Qcv QG QJa Qyb Qbv Qbr QaJb.

Import Qd1.
Lemma YiB2(start s t:state 64 HostMemory.HostMemory)bs arr:
(forall a,memory t a=memory s a) ->
(forall k,List.In k[strlit "heap_ptr";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->YdZ start s bs arr ->YdZ start t bs arr.
Proof.
intros Mem Keys Dom Byte(hp & world & item & H & Work & Cache & Place & Gap).
exists hp,world,item;refine(conj _(conj Work(conj _(conj _ _)))).
- unfold Yo;rewrite Keys by(now left);exact H.
- eapply Yh4;[exact Cache|lia|apply Keys;now right;left|exact Dom|exact Byte|intros;apply Mem].
- destruct Place as(lo & hi & L & Forest).
pose proof Cache as(_ & (_ & Slot) & _ & Room & _).
exists lo,hi;split;[exact L|].
eapply Yrp;[exact Forest|exact Slot|exact Room|intros;apply Mem].
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|];eapply Yb9Y;[exact Dom|exact Byte|exact Mem|exact R].
Qed.
End QZv.

Module Qaua.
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
Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Import HostMemory.
Import QaS1 QZv QeW QsX Qav4 QnZ QdD Qck Qb7 QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YaG1(start x y:S)bs arr:
Yl y=Yl x ->YdZ start x bs arr ->YdZ start y bs arr.
Proof.
intros E;apply(YiB2 start x y bs arr).
- intros a;exact(f_equal(fun s=>memory s a)E).
- intros k _;exact(f_equal(fun s=>FLOOKUP(globals s)k)E).
- exact(f_equal(@memaddrs 64 _)E).
- exact(f_equal(@be 64 _)E).
Qed.

Section Update.
Context(root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdZ start x bs arr).
 
Definition YfoR(x:S):=
exists hp,Yo x hp /\w2n hp<=w2n Yy /\
forall y top,Yo y top ->w2n hp<=w2n top ->
memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Live y.















End Update.
End Qaua.

Module Qtf.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition process_cache_exit(start s:S)bs arr tx msg fence first packet :=
exists world item(owns:word 64->N->Prop)bytes,
owns fence(w2n first-w2n fence) /\
(forall b len,YV item b len ->YS msg 176 b len) /\
owns packet bytes /\96<=bytes /\
Yba start world /\Yb7 s world bs /\
YaA s world item /\Yamf bs arr item /\
(forall b len,YV item b len ->w2n arr+128<=w2n b ->
YS b len packet 96 /\owns b len) /\
YZ s bs tx msg fence first owns.

Lemma process_exit_frame(start x y:S)bs arr tx msg fence first packet:
Yl y=Yl x ->
process_cache_exit start x bs arr tx msg fence first packet ->
process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame(world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(Yb7(Yl y)world bs);rewrite Frame;exact Place.
- exact(Yqb x y world item Live(f_equal(fun s=>(memory s,globals s))Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
assert(G:YcS y h owns((os++fs)++ws)).
{ refine(Yki x y h h _ _ Group0(N.le_refl _)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)_).
intros;exact(f_equal(fun z=>memory z _)Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(Yl y));rewrite Frame;assumption end end.
Qed.

Theorem process_exit_to_wrapper(start mid post last ret:S)bs arr tx msg fence first packet:
mapped post ->Yl post=Yl mid ->Ya post(strlit "out")packet ->
evaluate(Yku,post)=(Some(panSem.Return(ValWord packet)),last) ->
Yl ret=Yl last ->w2n msg+176<=w2n packet ->
process_cache_exit start mid bs arr tx msg fence first packet ->
YdZ start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)
as(world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
apply(YaG1 start last ret bs arr Final).
exact(YgGZ start post last bs arr tx msg fence first world item owns packet bytes _
M Out Room Own End Work Place Live Gap Apart Tables Run).
Qed.
End Qtf.

Module QL5.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qtf Qno Q98 Q3v QaA Qas QcP QbC Qbo QgK QaD.

Lemma allocation_active(s:S)bs tx msg fence first(small owns:word 64->N->Prop):
YaR s bs tx msg fence first owns ->
(forall b len,small b len ->owns b len) ->
YaR s bs tx msg fence first small.
Proof.
intros(h & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds)Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R & Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.

 
Theorem packet_cache_seed(start s en:S)bs pl rows n bo arr tx log buf msg fence first packet stop owns:
YmE s bs pl rows n bo arr tx log buf msg fence first ->
YdZ start s bs arr ->
YaR s bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->
FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start en bs arr tx msg fence first packet /\
YmE en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(world & item & Gaps & Place & Live & Journal & Group)
(h & w & q & Hw & Work & W & _ & Gap)Tables Cover Heap Span Key.
destruct Live as(hp & H & A & Cap & Low & Ready).
pose proof Ready as(Name & (_ & Slot) & _ & _ & R).
destruct W as(Name0 & (_ & Slot0) & _ & _ & R0).
rewrite Name in Name0;injection Name0 as <-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Ya6 s hp h item q(YaO _ _ _ R)(YaO _ _ _ R0)Addr).
subst q.
pose proof(YeJC s bs pl rows n bo arr tx log _ msg fence first _
(allocation_active s bs tx msg fence first _ owns Tables Cover)Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold Yo in Before,H;rewrite Before in H;injection H as <-.
pose proof Tables as(top & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in Ptr;rewrite Before in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap(N.le_refl _)Key Ready Place ltac:(lia))as(_ & NewPlace).
assert(NewLive:YaA en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yh4 s en packet stop world item Ready(proj1 Bounds)Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(Ykw s packet world item Low Ready b len Reg);unfold YA in Cell;lia. }
set(base:=Yma world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(YaKa s en bs tx msg fence first packet stop base Protected Before After Align
ltac:(lia)Bs Ts D B Keep)as More.
split.
- exists world,item,(Yag base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj(or_intror(conj eq_refl eq_refl))(conj _(conj Work(conj NewPlace(conj NewLive(conj _(conj _
(YAW en bs tx msg fence first _ More)))))))).
+ lia.
+ intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto.
+ intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(Ykw s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply YAW.
exact(allocation_active en bs tx msg fence first base _ More
(fun b len Own=>or_introl Own)).
Qed.


Import QOR.
Lemma creation_cache_frame(x y:S)bs pl rows n bo arr tx log buf msg fence first:
Yl y=Yl x ->
YmE x bs pl rows n bo arr tx log buf msg fence first ->
YmE y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame(world & item & Gaps & Place & Live & Journal & Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal
(YgR x y bs tx msg fence first _ Frame Group))))).
- change(Yb7(Yl y)world bs);rewrite Frame;exact Place.
- exact(Yqb x y world item Live(f_equal(fun s=>(memory s,globals s))Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
Qed.

Lemma allocation_heap_frame(s x y:S)packet stop:
table_heap_frame s x packet stop ->Yl y=Yl x ->
table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(Yl y));rewrite E;assumption end end.
Qed.
End QL5.

Module Qa51.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QG Qaf Qaa Qac QU Qbt QeK Qwk QaEa Qh5 Qbb3 QaA QaR QcP QbC Qdv Qi9 Qas Qrk Qsw QhX Qv9 QfG Qck Qbn Qfy Qb5 QaL Qbo Qad QJ Qaz QaD QY Qly QiK Qrw QaQ Qb7.
Import QgA QZ Qby QaW Qaj Qa8.
Import QQ Qab Qam Qae Qde.
Import QbaS Qic.
Import Qaq QbM.
Open Scope N_scope.


Import Qbcx Qtf Qaua QaBj QaG9 QEM QyV QL5.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=Yag regions packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) ->
(forall p z,reached Ycl en p z ->Ybt z log) ->
wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->
YmE en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
process_cache_exit start mid bs arr tx msg fence first packet.

Definition creation_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall route last packet stop,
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
YdZ start last bs arr.


Definition wrapper_cache_children site ls ret val:=
Ycvq start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
YmE site bs pl rows n bo arr tx log buf msg fence first ->
YdZ start entry bs arr ->
(sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).

Theorem wrapper_children_cache site ls ret val:
mapped start ->wrapper_cache_children site ls ret val ->
YlR5 start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache)as(Process & Create).
destruct Layout as(Named & Region & Cell & Low & _ & _ & _ & _ & Cat).
assert(Visit:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YCf s ret val(proj1 Ms)Run)as(packet & -> & Hp & _).
assert(Origin:forall p en,reached Ybe s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(YdLR s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Heap & Keys & Globals & Init).
pose proof(YaN _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(Yn _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cache Tables(fun b len Own=>or_introl(or_introl Own))Heap Span
(Globals(strlit "ws")ltac:(unfold YqZ;cbn;tauto)))as(Placed & ColdCache).
destruct Low as[->|Low].
- apply(YaG1 start last ret bs arr Frame).
exact(Create eq_refl route last packet stop(Origin _ _ To)AtRoute
End ltac:(lia)Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(YcZ3 route last packet msg(proj1 Mr)Out Msg
(YblK route last msg ptr _ Msg Target Low End)End)
as(en & mid & frame & post & Inside & Body & EnFrame & Message & ResultAt & Post & Bind & Result).
pose proof(YaN _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
refine(process_exit_to_wrapper start mid post last ret bs arr tx msg fence first packet
(path_mapped _ _ _ _ Mr ResultAt)Post Bind Result Frame Room _).
assert(Names:forall p z,reached Ycl en p z ->Ybt z log).
{ intros p z R.
exact(YlK Ybe s _ z log(proj1 Ms)
ltac:(split;vm_compute;reflexivity) (Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(Yl en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _(or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names(Origin _ _(Yn _ _ _ _ _ _ To Inside))
(Yn _ _ _ _ _ _ AtRoute Inside)Body ltac:(lia)Message Room Span
(allocation_heap_frame s route en packet stop Heap EnFrame)_
(YfV route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)
(creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)
(process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(Yl en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.
End Qa51.

Module QaXf.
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


Import QK9 Qr3 QlE Qcd Qe0 Qc9 Qds QBQ QuV QaR QasL.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaA QYI QlV QcH Qh0 QfR Qas QY QdI QaD QgK QK9 QHW QcP QaR Qaq Qar Qaz QrE.
Open Scope N_scope.

Import Qno.
Theorem YcRu(s:S)bs pl rows count bo arr tx log builder msg fence first:
Yak s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+YH<=w2n tx ->
Ybt s log ->(storage_before s tx fence /\forall tab,Yj s tx 32=Word tab ->Yj s tab 64=Word(n2w 1)) ->YyP s tx log ->
exists address,Ybs s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx) [].
Proof.
intros Active Base LogBound(Journal & Cap) ((address & _ & (_ & Addr) & EmptyRoot & Low & _) & Next)
(History & rn & Count & Limit & Targets).
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(Ybg s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yaj s tx 32(Yv outer))in Slot.
assert(address=Yv outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.

pose proof(proj1(proj1 Group outer I))as Ready.
assert(Row:YaM s hp outer)by exact(conj Ready(or_introl EmptyRoot)).
assert(Address:w2n log+YH<=w2n(Yv outer))by lia.
assert(Terminal:YgQ s(Yv outer)(n2w(Yas outer)*n2w 8)%w(YfM[])).
{ pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as NextSlot.
pose proof(Next _(proj2 Slot))as E;rewrite(proj2 NextSlot)in E;injection E as ->.
eexists;exists(n2w 1).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _);refine(conj Nodes(conj NextSlot _)).
intros i v Bound0;change(0<w2n i<1)in Bound0;lia. }
assert(Dir:Ym1 s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }

assert(NotOuter:forall i,w2n i<w2n rn ->Yj s(YgA log i)0=Word(Yv outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite EqI in Cell;injection Cell as <-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(YeOv s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yv outer),[];split;[|apply Yb6u].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));
[lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & Key & Old & Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj Group(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _);exact Gr.
- intros p(q & Bad & _);contradiction.
Qed.

 
Lemma Yd3H(s:S)bs pl rows n bo arr tx log buf msg fence first:
sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n log+YH<=w2n tx ->
Ybt s log ->
(storage_before s tx fence /\forall tab,Yj s tx 32=Word tab ->Yj s tab 64=Word(n2w 1)) ->
YyP s tx log ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
Yo9 s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Base Key Bound Names Cold Journal(ws & item & Loc & Placed & Cache & Gap & Group).
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(Yd8 s bs tx msg fence first _ _ Group _).
intros b len R;left;exact R. }
destruct(YcRu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Base Bound Names Cold Journal)
as(address & Rows).
pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Room & _).
assert(Apart:Yamg ws item bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YS;[lia|].
destruct(Loc b len Seg)as([Low|High] & _);lia. }
 
exists ws,(YE bs),(fun _ _=>False);split.
- exact(Yd8 s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+ refine(YNO s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YS in *;lia.
+ intros b len Bad;contradiction.
+ intros q Bad;contradiction.
Qed.
End QaXf.

Module Qafm.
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


Import Qtf QaMQ QaTT.
Import Qas QT QdI QQO QG7 QuV QaV QQ Qab Qd7 Qao QJ QaFq QaOM Qabi QcU QN Qaq Qad Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.

Import QasL QalQ Qb9 Qaoq QaS Qpa QOx Qaf8.

Local Example restore_ws:
call_global_check(strlit "ws")(preserves_key(strlit "ws")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

 
Definition cache_journal_clear(s:S) (bs arr tx log:word 64) :=
forall world item,YaA s world item ->Yb7 s world bs ->
forall b len,YV item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->
YEC s tx log b len.

Theorem restore_process_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->Yau s ->YbH bs tx log bo arr floor ->
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YPF(w2n tx)prior ->cache_journal_clear s bs arr tx log ->
evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place & Cache & Gap & Apart & Tables).
pose proof(YbD(strlit "ws")_(Ybw(strlit "ws")9)_ restore_ws s t _(proj1 M)Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(Y0i s t _ Run)as(last & W & _ & ->).
destruct(YJ2 s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YU7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_ & _ & (_ & _ & _ & Grow) & Reserve & Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top & _ & _ & _ & Ht & At & Ct & _).
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(Yl8 s h hp H Ptr)as Eq;subst h.
destruct(Grow(w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1 & P1 & Le & _).
pose proof(Yl8 last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
YA b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len(fun _=>False)L Size _
(QaOM.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(Yl8 s ht hp Ph Ptr);lia. }
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last(empty_locals last)bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(Yrp s last world bs lo hi(Yv item)Forest Eq Room).
intros a L U;apply(Below world(w2n bs-w2n world));unfold YA;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(Yh4 s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(Ykw s hp world item Low Ready b len Reg)as(L & Size & Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+ exact(Below b len a L Size Early Cell).
+ destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(YaSg s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False)Live Tables O(Clear world item Cache Place b len Seg Up Late)
ltac:(intros;contradiction)ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len(fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(Yl8 s ht hp Ph Ptr);lia.
Qed.
End Qafm.

Module QcMW.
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
Import QcH QvN Qb9 Qas QY QuV Qbj Qcc QaD QbE Qa5 Qaoq Qsl Qac Qag Qv0 QgK Qarv Qs3 QZ6 QeX QjA Qk2 QaG Qaq Qar Qad.
Import QiS.
Import QoU.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Import Qi0 Qafm QF9.

 
Lemma Yfbg(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames:
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
cache_journal_clear s bs arr tx log /\
exists address,YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros(_ & _ & _ & address & lo & prior & Le & Live & Floor & Gap).
split.
- intros world item Cache Place b len Seg Up Late cnt i hp r E Lt T H Ready No c k Part.
destruct Live as(count & inner & Name & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist & _).
rewrite Name in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
+ exfalso;apply No;exists 32;split;[cbn;auto|congruence].
+ destruct(N.le_gt_cases(w2n b+len)lo)as[Low|High].
* left;pose proof(Floor _ Reg);pose proof(YqX s hp r c k Ready Part);lia.
* apply(Gap hp r H Ready Reg b len c k);[|exact Part].
right;split;[lia|exists world,item;auto].
- exists address,prior;split;[exact Live|].
intros p R;exact(N.le_trans _ _ _ Le(Floor p R)).
Qed.
End QcMW.

Module QbdM.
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
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Import Parameters.
Import QG Qi3 QaCC QAE Qj8 QaC Qdu Qbt QhJ Qaq5 QhL QaJH QaGt Qaj Qai QbG Qab QA5 Qaw Qjm QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qak6 Qoq Qep Qat QaX Qak.
Import Qc0 Qao Qc5.
Lemma YdtV {F}(s t:state 64 F)(P:state 64 F->Prop)lower:
code s=Yi ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall q args x body ls rt v z,reached Qep.epilogue_call s q x ->
YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->Yl call=Yl s ->P call ->P z) ->
evaluate(Qep.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached Qep.epilogue_call s(Yh guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(YkY _ _ _ _ Run))). }
cbv[Yh guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydl _ _ _ _ _(fun x y v H=>Yih p eq_refl x y _ H)Body)as(mid & Choose & End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yl(set_locals(locals s)z)=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbI _ _ _ _ _ Choose Logic.I)as(vs2 & p & locals2 & shape2 & value & out & Args2 & Lookup & E & _ & ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _ eq_refl(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+ exists vs2;exact(conj Args2(conj Lookup(YkY _ _ _ _ Choose))).
+ pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as <-;exact Pen.
Qed.

Import Qi0 QcMW Qus Qgp Qafm QuV Qabi QcC QgD Qas.
Import HostMemory.

Lemma Yct4(s x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames dir:
Yl x=Yl s ->
Yau s ->Yx0 s dir(w2n tx) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
Yau x /\Yx0 x dir(w2n tx) /\cache_journal_clear x bs arr tx log /\
exists address,YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros Same Links Limit Head.
split;[exact(Yb8 s x Same Links)|].
split;[exact(Yzy s x dir(w2n tx)Same Limit)|].
apply(Yfbg x bs pl rows n bo arr tx log buf msg fence first frames).
exact(YiB bs pl rows n bo arr tx log buf msg fence first s x frames Same Head).
Qed.
End QbdM.

Module QaFX.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.

Section Interval.
Variables(s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses(H:Yo s hp) (End:Yo t top) (Al:aligned 3 top)
(Grow:w2n hp<=w2n top<=w2n Yy)
(Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YaA s world item ->Yb7 s world bs ->w2n bs<=w2n hp ->
YaA t world item /\Yb7 t world bs.
Proof.
intros W Keep(h & Ptr & A & Cap & Low & Ready) (lo & hi & Min & Forest)Bound.
pose proof(Yc7 s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low
(YDK s t hp top world item Ready(proj1 Grow)Dom Byte W Keep))))).
- pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Ready as(_ & (_ & Slot) & Size & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;lia.
Qed.

Variables(pl rows n bo arr log buf:word 64).
Hypotheses(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
(Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).

Lemma owning_interval(owns:word 64->N->Prop)world item:
YZ s bs tx msg fence first
(Yma world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->
YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & Layout)(q & os & fs & ws & Target).
pose proof(Yc7 s hp h H(proj1 Layout))as ->.
pose proof(Yc7 s hp q H(proj1 Target))as ->.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & W & G & _).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B' & T' & W' & G' & _).
assert(E:old=os /\fresh=fs /\warm=ws).
{ split;[|split].
- refine(YuV s hp hp bs _ _ _ B B' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(YuV s hp hp tx _ _ _ T T' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(YuV s hp hp msg _ _ _ W W' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YHe s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(Yb16 s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.

Import Qf3 Qcn.

Theorem packet_interval(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop)world:
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YZ s bs tx msg fence first other ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
YZ t bs tx msg fence first other /\
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More
(w & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & _ & Slot & (_ & Eq) & _ & Room & _).
rewrite Name in Slot;injection Slot as <-.
pose proof Group as(h0 & _ & _ & _ & Ptr0 & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(Yc7 s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New & P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG
ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart
(Frame _ world item Group Tables)))))))).
Qed.
End QaFX.

Module QUm.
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
Import QIQ QaFT QaCL QyV QaM0 QMx QaNs Qas QeL QT Qah Qcr Qc5 Qj7 QZ Qap Qko QaE Qaj QaD QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag Qiv Qw4 Qsh QXv Qaa QN QdY QG QlK.
Open Scope N_scope.
Import QoC Ql0 Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import QPb QbK1 QaW Qc5 QeL.
Section Effects.
Variable Reg:S->Prop.
Definition YY7(p:S)lower f:=
forall site x args b ls rt v y,
reached prologue p site x ->YJ site f args ->
QJ.entry_call x f args b ls rt ->
reached prologue p b(set_locals ls(dec_clock x)) ->
evaluate(b,set_locals ls(dec_clock x))=(v,y) ->Yaf v ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->Reg y.
Definition YhSY(p:S)lower:=
YY7 p lower(strlit "move_ether") /\
YY7 p lower(strlit "run_precompile") /\
YY7 p lower(strlit "emit_transfer_log").

Theorem Yami(p z:S)r lower:
(forall x y,mapped x ->Yk5 x y ->Reg x ->Reg y) ->
mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
YhSY p lower ->Reg z.
Proof.
intros Frame Mp Init Run Flow Time(Move & Dispatch & Emit).
assert(Check:Yd9 YFt prologue=true)by(vm_compute;reflexivity).
set(Tracked:=YaUC Reg).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(YbXs Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(YbdK Reg Frame)as Force.
refine(Force z(YtX prologue p Tracked Data YFt _ Mp _ Check p r z(reached_root _ _)(Yajk Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(Yajk Reg y(YP _ _ _ _ Body Mx)_).
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Writer:YY7 p lower f)by(destruct(Y1u f Name)as[->|[->| ->]];assumption).
exact(Writer site x args b ls rt v y At Here Enter Visit Body Good ltac:(lia)
(Force _(Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))).
Qed.
End Effects.
End QUm.

Module QrF.
Import Qb48 QaEM Qig Qew QbM QcU QaA.
Import Qv1 QdM.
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
Import QIQ QaPh QyV QMx QacN Qas QcA Qah Qcr Qau Qc5 Qan Qap QaE Qaj Qcu QaD QfE QQ QhN QQN QdW Qaf Qao QJ Qbv Qiv Qsh Qaa QN QdY QG QlK.
Import Qv1 QdM.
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
Import QIQ QaFT QaCL QyV QaM0 QMx QaNs Qas QeL QT Qah Qcr Qc5 Qj7 QZ Qap Qko QaE Qaj QaD QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag Qiv Qw4 Qsh QXv Qaa QN QdY QG QlK.
Open Scope N_scope.
Import QoC Ql0 Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import QaFX Qad QY Qae Qalu QpP QlV Qas QbM QUm Qtf Qno Qcn QcH QhX QaR QcU QaG.
Section Dispatch.
Variables(bo arr pl rows n bs cell msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache(start:S) (s:S):=
(YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\
YmE s bs pl rows n bo arr tx log buf msg fence first /\process_cache_exit start s bs arr tx msg fence first packet.

Theorem dispatch_cache_writer input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=live_child_cache start in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
YY7 Reg p lower(strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(ws & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YWn x y(strlit "run_precompile")args YgL ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top & End & Span).
assert(SB:sourceBase<=w2n YF)by(vm_compute;discriminate).
assert(Range:Yf4 en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yad _ _ _ D)as Base.
assert(Pure:YhO YgL=true)by(vm_compute;reflexivity).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(YgL,en)Hit Pure _ _ Run(YZo r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(Yair input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key YqZ ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(Yao _ _ Cl(YgL,en)C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws
Ptr End Align Span Dom Byte(All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto)) (All(strlit "ws")ltac:(cbn;tauto))
W Mem Tables Cold Cache)as(Group & New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0 & q0 & _ & _ & _ & _ & Own).
refine(proj2(YgQV en y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)
msg fence first hp top(w2n ws) (Yma w0 q0 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)
(or_introl(Ykg bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))
(path_mapped _ _ _ _ M Hit) (conj Own Registered)Ptr End Align Span Le ltac:(lia)ltac:(lia)_ Dom Byte Mem)).
intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(Yao(strlit "bal_accounts")YgW _(YgL,en)C _ _ _ Run);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(YgL,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.
End QrF.

Module QaDX.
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

Import Q7X Q8O QW1 Q83 QavA.
Local Abbreviation getter:=(Yh guestFn_get_account).

Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en key world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start world ->w2n YF<=w2n world ->w2n world<=w2n bs ->
w2n world<=w2n arr+128 ->w2n world<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall a,watch a ->w2n world<=w2n a) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y5g getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b & len & O & [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+ apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+ apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.

Theorem transfer_read_frame(body:prog 64)world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
YTd body ->YeM Yk6(phrase_tree_check YRs Y5j 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start world ->w2n YF<=w2n world ->w2n world<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(Empty:Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(Yabl en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
body Checked(fun s=>commit_rows s tx fence /\W s)mid val _ _ _ Me Run Cut Empty Init(conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame(Q & Words).
split.
2:{ intros a Seen;rewrite <-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct(Before a Seen)as(b & len & O & [_ BoundA]).
destruct(proj1 Reg)as(h0 & os & fs & wm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
pose proof(Fit b len O);lia. }
exact(YNQ s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R((S & h & Ptr & A) & Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R)a Seen)(Words a Seen)). }
destruct(YcM7 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(YNH z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg(Q & Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib & Bound & Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\YNS z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YNH z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YU4 x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+ apply(YjH x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+ apply(YC4 x z a v Code);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QaDX.

Module QatF.
Import Qae QaL QaR.
Import alignment.
Import Qak QbV Qa4.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qtf Qno Q98 Q3v QaA Qas QcP QbC Qbo QgK QaD.


Import Qv3.
Import QaTT Qos QcH QlV QZ QY.

Lemma live_placed_message_write(s t:S)bs hp top world item msg i:
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
(forall b len,YV item b len ->YS msg 176 b len) ->
YaA s world item ->Yb7 s world bs ->
YaA t world item /\Yb7 t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap(h & Ptr & _ & _ & Low & Ready) (lo & hi & Min & Forest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Ready as(_ & (_ & Slot) & _ & Earlier & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yh4 s t hp top world item Ready(proj1 Span)W D B _).
intros b len a Reg Cell;apply Keep.
+ pose proof(Ykw s hp world item Low Ready b len Reg);unfold YA in Cell;lia.
+ intros E;apply(f_equal w2n)in E;unfold YA in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.

Theorem packet_cache_message_write(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet i:
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
i<=168 ->i<>152 ->i<>160 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep(world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep
(fun b len Seg=>proj2(proj2(Gaps b len Seg)))Live Place)as(New & P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep MsgGap L Placed)as(NewQ & PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(Ybkp s t bs tx msg fence first _ hp top i Off AA AK Group
(or_introl(or_intror(conj eq_refl eq_refl)))H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(Ybkp s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.
End QatF.

Module Qb5i.
Import Qu5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qas QT QU QdI Q8O QbC Qan Qaj QQ Qab Qai Qdp Qbn QJ QUl QVf QAv QbxE QW1 QcbT QcU QhK Q7X QavA Qaa QN QG QAy QaJe Q1m QdZ QcC.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.

Theorem Yj8m input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb5 20 owns sender ->Yb5 20 owns recipient ->
Ybt en log ->YbH bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->Yau t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo InitialRows Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym2 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->Ybt u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto).
refine(proj2(proj1(proj2(YeZc en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False)
(fun s=>commit_rows s tx fence /\Yau s)lower ret _ Me(conj InitialRows Links)Init
(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)))).
- intros x z h top _ R Frame Upper(C & W);split.
+ exact(YNQ x z bs tx msg fence first owns h top(proj1 R)Protect Frame C).
+ exact(YsY x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg(Rows & Held).
+ assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key /\Yb5 20 owns key).
{ destruct(YSL en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value key D U P Nib Sponge Bl Arr Floor O To Body Time Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E)Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Body Time Room
(fun _ E=>False_rect _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next & End & W).
refine(conj End(conj(conj Next _)W)).
exact(proj1(Ya7g getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value(fun _=>False)
D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)To Body Time Room Sub(fun _ E=>False_rect _ E)Updates
(Y8t _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Operand)Reg Held)).
+ assert(Key:exists key,Ya u(strlit "addr")key /\Yb5 20 owns key).
{ destruct(YND en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
destruct(YeQ7 u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
(path_mapped _ _ _ _ Me At)Addr Operand Sub Room BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body Held)as(Next & End & L).
exact(conj End(conj(conj Next L)(fun _ E=>False_rect _ E))).
Qed.
End Qb5i.

Module QbPX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD QY QT QbOc Qc5 QeO QfF QZ QbF Qap Qak QaE QbK QaV QQ Qab Qbq QdW Qao QJ QaW Qac Qag QAv Qbpr QcU Qic Q8U Qaa QN QOC QlK Qaer QwQ Qad Qbo QcC.
Import QhH QEJ Qel.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Transfers.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
 
Definition Yfak(Inv:state 64 F->Prop):=
(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y) /\
(forall x y hp q r,mapped x ->table_heap_frame x y hp hp ->
(q=Yh guestFn_frame_exception \/globals y=globals x) ->
evaluate(q,x)=(r,y) ->Inv x ->Inv y).

Definition YgCQ(Inv:state 64 F->Prop) (s:state 64 F)lower:=forall en,
reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
lower<=clock(snd(evaluate(prologue,en))) ->reg en ->
forall site f args x body ls rt r z,Ycke f=true ->YJ site f args ->
reached Yug(YBV en msg)site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->reg x ->
Yau x ->reg z ->Inv x ->Yau z /\Inv z.

Theorem Yj8D(Inv:state 64 F->Prop)(s t:state 64 F)child rec ret lower(watch:word 64->Prop):
watch(msg+n2w 104)%w ->
(forall a,watch a ->w2n a+8<=w2n packet \/Yen child rec a) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
YD s child ->YG child ->Ybd s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Yj s msg 104=Word(n2w 0) ->Yj s child 112=Word msg ->
YcNc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s lower ->
Yfak Inv ->Inv s ->YgCQ Inv s lower ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->
Yau s ->reg t /\Yau t /\Inv t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros CodeCell Safe M Owned Room Active Fr Empty Cur Low Gap Zero Link Sites(Data & Heap)Seed Actions Run Time Init Links.
set(G:=fun x:state 64 F=>reg x /\(forall a,watch a ->memory x a=memory s a) /\Yau x /\Inv x).
assert(Initial:G s)by exact(conj Init(conj(fun _ _=>eq_refl) (conj Links Seed))).
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R & W & V & IX);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a K))|split;[exact(Yb8 x y E V)|]].
exact(Data x y(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)IX). }
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->YatE x y ->(q=Yh guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->(forall a,Yen child rec a ->memory y a=memory x a) ->G x ->G y).
{ intros q x y r Mx(Keys & Words)Kind Ex High(R & W & V & IX).
destruct(evaluate_invariants _ _ _ _ Ex)as(Dom & _ & Byte & _).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Mx R Owned Room Frame _ _);apply Keys;cbn;tauto|].
split;[|exact(conj(YsY x y bs tx msg fence first owns hp hp(proj1 R)Frame V)(Heap x y hp q r Mx Frame Kind Ex IX))].
intros a K;refine(eq_trans _(W a K));destruct(Safe a K)as[B|A];[apply Words;destruct(Fits _ _ Owned)as(_ & _ & Hi);lia|exact(High a A)]. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R & W & V & IX);pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(Data x y Eq Dom Byte IX)as IY;injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros a K;rewrite Mem;exact(W a K)|exact(conj(YsY x y bs tx msg fence first owns h h(proj1 R)H V)IY)]]. }
destruct(YRV s t ret(proj1 M)Run)as(en & z & before & last & Entry & C & At & Path & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yaf r ->G z).
{ intros r Ev Good;assert(LinkEn:Yj en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Entry)Link)).
assert(Aen:YD en child)by(change(YD(Yl en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Yca en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yug YjT)(YBV en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YUX en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en Yug(YBV en msg))by(eapply reached_child;[exact Both|constructor]).
refine(YfKF en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_ & W & _);unfold Yj;rewrite(W _ CodeCell);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaN _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Pre(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaN _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry & Keep) & Logs).
split;[exact Ry|split;[intros a K;exact(eq_trans(Keep a K)(proj1(proj2 Px)a K))|]].
exact(Actions en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx(proj1(proj2(proj2 Px)))Ry(proj2(proj2(proj2 Px)))). }
assert(Work:G before /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v & Ev & Done & E)|(err & handler & Ev & Err & E & Hcode & Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(Yb7a en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yl before));rewrite E;exact(YP _ _ _ _ Ev Men).
- destruct(Yg9 handler before err Hcode Err Catch)as(v & ls & u & rv & _ & Arg & Hand & Res).
set(h:=set_locals ls(dec_clock handler))in *.
assert(Eh:Yl h=Yl z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite Eh;exact(YP _ _ _ _ Ev Men)).
pose proof(Yb7a en z _ C Ev)as(A & K).
assert(Ah:YD h child)by(unfold YD;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:Ybd h)by(change(Ybd(Yl h));rewrite Eh;refine(YsF _ en z _ _ _ Ev);change(Ybd(Yl en));now rewrite Entry).
pose proof(YcPL h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
split;[apply(Same u before Res);exact(Scratch _ h u _ Mh Foot(or_introl eq_refl)Hand(proj2(Ynl h u child rec v rv YqA handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand)) (Same z h Eh(Body _ Ev eq_refl)))|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YJQ h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yl before));rewrite Res;exact(YP _ _ _ _ Hand Mh). }
destruct Work as(Gb & Kb & Mb);enough(G t)by exact(conj(proj1 H)(conj(proj1(proj2(proj2 H)))(conj(proj2(proj2(proj2 H)))(proj1(proj2 H))))).
apply(Same last t End).
destruct(YIT before last rec ret Kb Tail)as(Gl & Stores).
apply(Scratch Y9g before last(Some(panSem.Return ret))Mb);[|exact(or_intror Gl)|exact Tail| |exact Gb].
2:{ intros a A;destruct Stores as[E|(_ & Keep)];[now rewrite E|exact(Keep a(proj2 A))]. }
split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_ & Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
rewrite Yq in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Transfers.
End QbPX.

Module QbHR.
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
Import QaQn QfI Qbe QaB QY QT QU Qvz QQ QanS Qab Qac Qag Qaf QJ Qbs QN QdY QadL Qad Qbo Qam QawJ Qav Qae.

Module Receiver.
Open Scope N_scope.

Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y7w(strlit "r"))
(Seq add_amount(Seq(YaqB(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yh guestFn_u256_add,fields)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Ykzq {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YPO _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(YaB(Y7w(strlit "r"))_ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(Yagt before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaB add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(YcW copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(YN _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@YsA F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yl sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in *;rewrite Bind;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YbCk copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(YaB(YaqB(strlit "r"))_ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YbWz sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yaa hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(YbAH sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YP _ _ _ _ Write(YP _ _ _ _ Add(YP _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaB commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply YoG in Return;subst finish.
destruct(YcW updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(Yai updated _ _ _ _ _ _ _ _(YN _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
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
Import Qa6G.
Import QT QBZ QU Qbpv Q6Q QaD QNI QaM QQ Qa6 Qab Qe7 Qd7 Qag Q4K Qaf Qao QJ Qbv Qaa QN QdY Qaz Qby Qam.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target YakY[]move=Some receiver_balance_suffix /\
YakY receiver_balance_suffix=true /\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qav4 Qbpu Qbm1 Qbm0 Qbo Qad Qae Qc5 QeV QaV.
Import alignment.
Local Example move_writer_decls:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
Yeu(strlit "acct_copy")=true /\Yeu(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QjN Qac.
Local Opaque Yi.
Theorem Yffm {F}(en t:state 64 F)(R:state 64 F->Prop)ret:
mapped en ->R en ->
(forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,YJ p getter args ->YcC move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(YgP _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(YaZs en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ya0V en pre R M Init Same Read At)as Before.
destruct(YaZq en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YP _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(YcG x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(YaZn u y h v Mx Ptr Al Max Body)as Frame.
destruct(Yaur u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YP _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(YcG x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbQ _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Receiver.Ykzq s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(Yjy _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbHR.

Module QMb.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qtf Qno Q98 Q3v QaA Qas QcP QbC Qbo QgK QaD.


Import Qv3.
Lemma live_placed_at_open(s t:S)bs hp top world item:
table_heap_frame s t hp top ->w2n bs<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YaA s world item ->Yb7 s world bs ->
YaA t world item /\Yb7 t world bs.
Proof.
intros Frame Bound W(h & Ptr & A & Cap & Low & Ready)Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s t hp top hp bs world item Frame(N.le_refl _)W Ready Place Bound)as(New & Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yh4 s t hp top world item Ready(proj1 Bounds)W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(Ykw s hp world item Low Ready b len Reg);unfold YA in Cell;lia.
Qed.

Theorem packet_cache_open(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:
table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W(world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia)W Live Place)as(New & P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia)W L Placed)as(NewQ & PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal
(YsX s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(YsX s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.
End QMb.

Module QcMX.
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
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start p s ->lower<=clock t ->
((p=commit /\Ybt s log) \/ (p=getter /\wrapper_packet_origin start lower getter s msg packet)) ->
mapped s ->Ya s(strlit "addr")key ->Yb5 20 owns key ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
Live s ->commit_rows t tx fence /\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit & Query)Owned Room(BL & LB & BA & AT & AF)Rows Run
((Tables & Catalog) & (w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Yma w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YhY s bs tx msg fence first owns _ Tables
(YhY s bs tx msg fence first X other Group Extra)). }
assert(Q:Yb5 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b & len & O & C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\YA b len a /\
~(w2n log<=w2n a<w2n log+YH)).
assert(Sub:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len /\YA b len a).
{ intros a(_ & b & len & O & C & _);exists b,len;auto. }
assert(Post:commit_rows t tx fence /\
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\
forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> & J & Cap)|(-> & Origin)].
- exact(Yb8B s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret
M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))
ltac:(intros a(_ & _ & _ & _ & _ & Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front & _ & _ & nib & Nib & Early).
assert(Order:Ya9 start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w
D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret
(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub
(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next & (New & Cat) & Keep).
split;[exact Next|].
pose proof New as(top & _ & _ & _ & After & Al & Limit & _).
destruct(Yhk p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)
(ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' & Ptr & Grow & _).
unfold Yo in After;rewrite After in Ptr;injection Ptr as <-.
assert(Stable:Yb7 t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t w bs lo hi(Yv item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:YaA t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yh4 s t h top w item Ready Grow
(Yao _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(Ytb s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YA in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(Yd4 t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd4 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd4 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End QcMX.

Module QaHG.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo QsS Q4L QaR QhX Qv9 QbM QQ QN QT QhH QEJ QP4 QeG Qap QZ QbF Qaq.
Open Scope N_scope.

Import QcU Qag.
Import Qa22 Qac QaW Qbv Qao Qc5 QJ Qaf Qaa QeV Qd7 Qam Qab Qad Qae QU.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YaOg:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\Yeu(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.

Import QbHR QMb QrF QUm Qno Qtf Qcr QdW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcMX QaJe Q1m Q7X QdI Q83 QhK Qai Qdp QlV QpP Qas QG.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Strong s:=(commit_rows s tx fence /\Live s).
Definition move_seed(s:S):=
commit_rows s tx fence /\
exists sender recipient,Ya s(strlit "sender")sender /\Ya s(strlit "recipient")recipient /\
Yb5 20 owns sender /\Yb5 20 owns recipient.

Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
(forall s,reached move en commit s ->Ybt s log) ->
YbH bs tx log bo arr floor ->
mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows & sender & recipient & Sender & Recipient & QS & QR).
set(R:=fun x:S=>exists y,mapped y /\Strong y /\Yx x=Yx y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial & Ru & Cold & Cache)Frame W Names Ix.
split.
{ destruct Cold as(world & item & _ & _ & _ & _ & Tables).
exact(YNQ u v bs tx msg fence first _ h top Tables(or_introl(Ykg _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(YgJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaN _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key /\Yb5 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YSL en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YND en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
assert(Route:(b=commit /\Ybt u log) \/ (b=getter /\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower b u v key value D Start U P(Yn _ _ _ _ _ _ Root At)ltac:(lia)
Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YP _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(Yffm en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y _ args body ls rt r C(proj2 YaOg)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 YaOg)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.


Definition move_seeds(p:S)lower:=
forall site x args ls rt v y,
reached prologue p site x ->YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args move ls rt ->
reached prologue p move(set_locals ls(dec_clock x)) ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).

Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->Ybt s log) ->
YbH bs tx log bo arr floor ->
mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
move_seeds p lower ->YY7 Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcG x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(Yn _ _ _ _ _ _ Root Visit)O
(fun s Path=>Journal s(Yn _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init
(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End QaHG.

Module QCc.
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
Import QaA QgD Qas QY QT Qdd QdI QbOc Qa4d Qbr0 Qc5 QbC Qj7 Qan QZ Qap Qbxj QbKF Qko Qak Qbg QaE Qaj QaD QbK QaV QQ QeV Qmc Qab Qai Qbq Qdp Qbn Qd7 QdW Q3B Qaf Qao QJ QbPv Qac QAv Qb5i QbPX QW1 QcU Qic Qarc QhK Q7X QbYY QXv Qaa QN Qaq QG Qad Qbo QkD Qam QatN QdZ QcC.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import QrF QaHG Qno QpP Q83 QlV QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Definition transfer_fields(s:S)msg tx fence frame owns:=
commit_rows s tx fence /\Yj s frame 112=Word msg /\
(exists src,Yj s msg 16=Word src /\Yb5 20 owns src) /\
(exists dst,Yj s msg 32=Word dst /\Yb5 20 owns dst).

Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma transfer_fields_move(p:S)child lower:
mapped p ->YD p child ->YG child ->Live p ->
transfer_fields p msg tx fence child owns ->
move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr(RegP & (world & item & _ & _ & _ & _ & Tables) & _) (Rows & LinkP & (src & From & QS) & dst & Dst & QD)
site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Yca p child 112 Mp Fr ltac:(lia)eq_refl)).
destruct(YczD p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)
as(_ & Sender & Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(YbiG p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(YNQ p en bs tx msg fence first _ h h Tables
(or_introl(Ykg _ _ _ _ _ _ _ _ _ _ _))F Rows).
Qed.

Lemma transfer_fields_launch(post launch p:S)hp child:
Live post ->table_heap_frame post launch hp hp ->Yl p=Yl launch ->
Yj p child 112=Yj post child 112 ->
transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros(_ & (world & item & _ & _ & _ & _ & Tables) & _)HF Eq Link
(Rows & Msg & (src & From & QS) & dst & Dst & QD).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & MF & FH & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(Yl p)tx fence);rewrite Eq.
exact(YNQ post launch bs tx msg fence first _ hp hp Tables
(or_introl(Ykg _ _ _ _ _ _ _ _ _ _ _))HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->Yj p msg off=Yj post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>Yj z msg off)Eq:Yj p msg off=Yj launch msg off).
unfold Yj;apply(table_older_words _ _ _ _ HF);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.
End QCc.

Module QadI.
Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QRV QbW Qbm Qcb Qbx Qa4 Q7X.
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
Import QaA QgD Qas QY QT Qdd QdI QbOc Qa4d Qbr0 Qc5 QbC Qj7 Qan QZ Qap Qbxj QbKF Qko Qak Qbg QaE Qaj QaD QbK QaV QQ QeV Qmc Qab Qai Qbq Qdp Qbn Qd7 QdW Q3B Qaf Qao QJ QbPv Qac QAv Qb5i QbPX QW1 QcU Qic Qarc QhK Q7X QbYY QXv Qaa QN Qaq QG Qad Qbo QkD Qam QatN QdZ QcC.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import QrF QaHG Qno QpP Q83 QlV QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import Q7X QamX QCc QaTT.

Lemma Yh6N(s t:S)bs tx msg fence first owns h top i:
YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo s h ->Yo t top ->w2n h<=w2n top ->i<=168 ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Own Ptr Top Span Off D B Ts Keep(Storage & bound & Hb & Seed).
destruct R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _ & _ & _ & Tx & _ & Gr & _).
unfold Yo in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
split.
{ refine(YDb s t tx fence Storage D Ts _);intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
exists top;split;[exact Top|refine(Yaox t tx h top _ Span)].
apply(YVK s t tx h Seed D B).
- unfold Yj;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite Yq in * by(pose proof(w2n_lt h);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(Ya6 s h h q r Rq(YaO s h r Ready)).
change(Yj s tx 16=Word(Yv q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Yc1 s h r b len Ready Seg)as(L & H).
apply Keep;[lia|intros E;apply(f_equal w2n)in E;destruct Separation;lia].
Qed.

Theorem YwK(s t:S)bs tx msg fence first owns h top i frame(reg:word 64->N->Prop):
YZ s bs tx msg fence first reg ->reg fence(w2n first-w2n fence) ->
Yo s h ->Yo t top ->w2n h<=w2n top ->i<=168 ->i<>16 ->i<>32 ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
Yj t frame 112=Yj s frame 112 ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros R Own Ptr Top Span Off S16 S32 D B Ts Keep Link(Q & L & Src & Dst).
split;[exact(Yh6N s t bs tx msg fence first reg h top i R Own Ptr Top Span Off D B Ts Keep Q)|].
destruct R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Eq:forall j,j<=168 ->j<>i ->Yj t msg j=Yj s msg j).
{ intros j Range Diff;unfold Yj;apply Keep;[|intros E;apply(f_equal w2n)in E];
repeat rewrite Yq in * by(pose proof(w2n_lt h);lia);lia. }
rewrite Link,(Eq 16 ltac:(lia)ltac:(lia)),(Eq 32 ltac:(lia)ltac:(lia));auto.
Qed.
End QadI.

Module QAw.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).

Definition depth_data(s:S):=
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA s msg) /\
(YmE s bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start s bs arr tx msg fence first packet) /\
transfer_fields s msg tx fence ev addresses.

Lemma depth_data_live(s:S):depth_data s ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s /\
transfer_fields s msg tx fence ev addresses.
Proof.
intros(((Gr & hp & parts & records & zones & old & fresh & index & H & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) & _) & Cache & Fields).
split;[split;[split;[exact Gr|]|exact Cache]|exact Fields].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma depth_data_frame(s t:S):
YG ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_data s ->depth_data t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep((Gr & Ix) & (Cold & Cache) & Fields).
pose proof(proj1 Gr)as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Msg & End & _).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)
by(intros;apply Keep;[assumption|lia]).
split.
- exact(YHT s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Ms Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)Gl)Dom Byte W).
- split.
+ refine(packet_cache_message_write start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom Byte W Cold Cache);intros;now rewrite Gl.
+ refine(YwK s t bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ W _ Fields);[now rewrite Gl|].
destruct Rec as(_ & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold Yj;apply Keep;[intros E;apply(f_equal w2n)in E;repeat rewrite Yq in E by lia;lia|
rewrite Yq by lia;lia].
Qed.

Theorem depth_data_calls(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
depth_data en ->owns fence(w2n first-w2n fence) ->
evaluate(YaX,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->depth_data call ->depth_data y) ->
depth_data z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:YdX YaX en depth_data YaX).
{ refine(YbdT en ev msg depth_data M A R C(proj1(proj2(proj2(proj2 Seed))))
(fun s t=>depth_data_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbQ YaX en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_data_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End QAw.

Module QOz.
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
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_data_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem account_data_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->Yyh f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->account_data_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t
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
destruct Prior as((Gr & Ix) & (Cold & Cache) & Fields).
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
End QOz.

Module Qaz6.
Import Qae.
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
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.

Import QON QrE QcD Qac0.
Import pan_commonProps.
Import QbCU QRV.
Import Qaah QamX QxQ Qcb QlC.
Definition YBg(side:option bool):=
match side with Some true=>block_rows++[YaC]|Some false=>tx_rows|None=>message_access_rows end.
Definition YLr(side:option bool)(bs tx msg:word 64):=
match side with Some true=>bs|Some false=>tx|None=>msg end.
Theorem YcXA {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool)row dst key value ret peer j kept prior:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
List.nth_error tx_rows j=Some peer ->(match in_block with Some false=>row<>peer|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
Yj s tx(record_offset peer)=Word(Yv kept) ->Ybb s prior kept ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall b len a,YV kept b len ->YA b len a ->memory t a=memory s a.
Proof.
destruct in_block as[b|].
{ destruct b;[exact(YbW9 s t bs tx msg fence first owns true row dst key value ret peer j kept prior)|exact(YbW9 s t bs tx msg fence first owns false row dst key value ret peer j kept prior)]. }
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Index Different Slot Field Kept M T K V Run.
destruct(Ybg s tx _ fresh peer Tx(List.nth_error_In _ _ Index))as(xs & q & ys & Eq & (_ & Sl) & _ & Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(Ya6 s hp prior q kept(proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
destruct(Ybg s msg _ warm row Warm Member)as(pre & target & post & U & (_ & Cell) & _).
cbn[YLr]in Slot;rewrite Slot in Cell;injection Cell as E;subst dst.
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;right;rewrite U;apply in_elt).
assert(Distinct:Yv target<>Yv q).
{ rewrite U,app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yv((old++fresh)++pre))(map Yv post)(Yv target)ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt. }
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.

intros b len a Seg Cell.
destruct Rq as(Base & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L & Len & Hi).
exact(YjU s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi
(proj1(YeZ _ _)(proj2 Gr target q It Iq Distinct)_ _ Seg)Cell).
Qed.
Theorem YeIs {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
storage_before s tx fence ->Yj t tx 32=Yj s tx 32 ->
storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab & TxName & (Dom & Field) & Root & Below & End)Preserve.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(YcXA s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yv q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yv q);split;[rewrite(YA5 s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold Yd5,Yj in *.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem Ygna {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
(match in_block with Some false=>row<>YvT|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YNS s tx bound ->Yj t tx 16=Yj s tx 16 ->
YNS t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YVK s t tx bound Seed D B Field);intros item Cell Ready.
exact(YcXA s t bs tx msg fence first owns in_block row dst key value ret
YvT 1%nat item bound R Member eq_refl Diff Slot Cell
(YaO s bound item Ready)M T K V Run).
Qed.

Theorem YawM {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,w2n Yy<=w2n a ->memory t a=memory s a).
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Slot M T K V Run.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\Yv target=dst).
{ destruct in_block as[[]|];cbn[YLr]in Slot.
- destruct(Ybg s bs _ old row Block Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite U;apply in_elt|auto].
- destruct(Ybg s tx _ fresh row Tx Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite U;apply in_elt|auto].
- destruct(Ybg s msg _ warm row Warm Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;right;rewrite U;apply in_elt|auto]. }
destruct Selected as(target & It & <-).
destruct(proj1 Gr target It)as(Ready & Avoid);split.
- intros b len a O C;destruct(Bounds b len O)as(L & Size & Hi).
exact(YjU s t hp target key value ret Ready Ptr Max M T K V Run b len a L Size Hi
(proj1(YeZ _ _)Avoid b len O)C).
- exact(YJ9 s t hp target key value ret Ready Ptr Max M T K V Run).
Qed.
End Qaz6.

Module QaWm.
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
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).
Theorem mark_data(s t:S)side row dst key value ret:
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
List.In row(YBg side) ->
(match side with Some false=>record_offset row<>32 /\row<>YvT|_=>True end) ->
Yj s(YLr side bs tx msg)(record_offset row)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->
P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post(((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Yma w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YhY s bs tx msg fence first owns _ Tables
(YhY s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).

destruct(Post R(fun _ _ O=>or_introl O)(conj(conj Full Cat)Ix))as((New & Catalog) & Sep).
destruct(YawM s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep & High).
split;[split;[exact(conj(Yd4 t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.

pose proof New as(top & _ & _ & _ & After & Aligned & Limit & _).
destruct(Yhk(Yh guestFn_htab_set)s t(w2n h)ret(proj1 M)
eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(top' & Pt & Grow & _).
unfold Yo in After;rewrite After in Pt;injection Pt as <-.
assert(Stable:Yb7 t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t w bs lo hi(Yv item)Forest Eq Span).
intros a Low HighA;apply(Keep(n2w 88)(w2n bs+80-88));[right;left;left;apply Ykg|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:YaA t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(Yh4 s t h top w item Ready Grow
(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd4 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd4 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).

- assert(Tx:forall j,j+8<=72 ->Yj t tx j=Yj s tx j).
{ intros j J;unfold Yj;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->Yj t msg j=Yj s msg j).
{ intros j J;unfold Yj;apply(Keep fence(w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
+ split.
* exact(YeIs s t bs tx msg fence first R side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Storage(Tx 32 ltac:(lia))).
* pose proof New as(top & _ & _ & _ & After & _);exists top;split;[exact After|].
apply(YNH t bs tx msg fence first R bound top New After).
exact(Ygna s t bs tx msg fence first R bound side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Acct(Tx 16 ltac:(lia))).
+ split.
* unfold Yj;rewrite High;[exact Link|].
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* rewrite(Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.
End QaWm.

Module Qc74.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qdp Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Theorem YgRm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybb s h target ->Yv target=dst ->Yay s h target) ->
Yb5 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YbA t msg) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(YgZ9 s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>Ycr parts records zones packet bytes /\YzQ t top parts records zones msg).
assert(After:YSj t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))as Global.
refine(Yd2H s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep(Packet & Heat).
destruct(YfhZ s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=Yd4B owns msg old fresh index)in *.
assert(Q:Yb5 20 ext key).
{ destruct Query as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(YlJI s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep).
exists top,(Yvu parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[exact(conj(proj1(YbNT s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|].
refine(Ydz5 t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qc74.

Module QcMY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qco QaO Qe2 QaI.
Import Qa4 QBA QHy Qra QPK QfJ Qds QcD QkU Qc9.
Import Qe0 QaG Qar.
Lemma YkSc {F}(s:state 64 F)hp tab size stride arrays:
YWK s hp tab size stride arrays ->Yj s tab 72=Word(n2w 0) ->
Y2r s hp tab size stride arrays.
Proof.
intros(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Balance & Range & Bounded & Shape)Zero.
assert(Empty:slots=[]).
{ destruct slots as[|slot rest];[reflexivity|].
destruct Pool as((_ & H) & _ & Valid & _);change(Yj s tab 72=Word slot)in H.
rewrite Zero in H;injection H as <-;inversion Valid as[|i xs(Positive & _)Rest];subst.
change(0<w2n(n2w 0:word 64)<w2n next)in Positive;change(0<0<w2n next)in Positive;lia. }
subst slots;unfold YsZ in Balance;cbn[length N.of_nat]in Balance;rewrite N.add_0_r in Balance.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(-> & Root & _)|(Positive & root & tag & Routed)].
- change(w2n next=1)in Balance.
assert(E:next=n2w 1)by(rewrite <-(n2w_w2n next),Balance;reflexivity).
subst next;left;exact(conj Lay(conj Head Root)).
- assert(Ne:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Ne in Balance.
right;exists pos,next;split;[|exact(conj Range Balance)].
split;[exact(conj Lay Head)|exists root,live,tag;auto].
Qed.
Theorem YeBF {F}(s:state 64 F)hp row:
Ybb s hp row ->Yj s(Yv row)72=Word(n2w 0) ->Yay s hp row.
Proof.
intros(L & Width & Wide & Live)Zero;exact(conj L(conj Width(conj Wide(YkSc _ _ _ _ _ _ Live Zero)))).
Qed.
End QcMY.

Module QR2.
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
Import Qc74 QaG QcMY QaoK QDL.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).




Theorem warm_body_data(call z:S)dst actual v:
(forall b len,base b len ->owns b len) ->YG ev ->mapped call ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->
YzE call msg dst ->Yb5 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed(Bind & Free) (Fit & Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z None(Build_record_table 152 20 24 4)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)I Bind D K V Eval _ Seed).
intros R Inc((Old & Cat) & Sep).
assert(Strong:forall hp row,Yo call hp ->Ybb call hp row ->Yv row=dst ->Yay call hp row).
{ intros hp row Ptr Ready Name;apply(YeBF call hp row Ready);now rewrite Name. }
assert(Q:Yb5 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(YgRm call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual(n2w 1)v R
(conj Old Cat)Sep
ltac:(apply Inc,Sub;left;left;left;left;auto)ltac:(apply Inc,Sub;left;left;right;auto)
ltac:(apply Inc,Sub;left;right;auto)Bind Strong Q M D K V Eval)as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog)Ix).
Qed.
End Storage.
End QR2.

Module QRk.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Definition dispatch_phase(en:S) (R:word 64->N->Prop)site f x :=
(R=owns /\Y00 site f=true) \/
(exists key top mid,R=Yag owns key top /\YNV site f=true /\
reached YaF en Yj8 mid /\reached Yj8 mid site x /\
Ya mid(strlit "daddr")key /\aligned 3 key /\w2n key+24<=w2n top /\YaAp mid ev msg).
Theorem phased_dispatch_calls(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(YaF,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaF en Yy6 gate ->P gate ->YaqV gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase en R site f x ->Yyh f=true ->f<>strlit "memcpy" ->YJ site f args ->
reached YaF en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms((Gr & Ix) & (Cold & Cache) & Fields)hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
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
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) ->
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
+ pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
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
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(YKN _ _ _ _ _ Run Good)as ->.
destruct(YaqU _ _ Frame)as(i & Inside & ->).
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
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
pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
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
refine(Move x y Mx Prior h(Yaa h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ymq h nb)
ltac:(pose proof(Fit Max);lia)_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(Ya3Q f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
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
pose proof(proj1(proj1(proj1 Prior)))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(Ybd1 s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yaa h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ymq _ _)ltac:(lia)_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YP _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yaa h(n2w 24))in *.
set(R:=Yag owns h top).
assert(Expanded:YZ mid bs tx msg fence first R).
{ refine(Y8S s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1 Prior)))Ptr Top(Ymq _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_ & Cat) & Sep) & Rest);exact(conj(conj(conj Expanded Cat)Sep)Rest). }
assert(Copied:YaAp mid ev msg).
{ exact(Ya15 s mid ev msg bs tx fence first h owns(proj1(proj1(proj1 Prior)))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yj8 mid site x ->YNV site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yj8(fun _=>false)YNV(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)
as(((Rt & Cat) & Sep) & Rest).
exact(conj(conj(conj(Yd4 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:YdX YaF en P YaF).
{ refine(Check owns en YaF copy_leaf Y00 Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End QRk.

Module QS0.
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
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).



Theorem code_mark_data x z body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
mapped start ->reached QG.entry_call start(YkU transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ynp transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & _).
destruct(YA0 x transaction_code body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z(Some false) (Build_record_table 40 52 56 8)dst actual(n2w 1)v Mx Rec Sub
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(split;discriminate)Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(YeOj start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len(Sub b len Own))M At KeyAt En Eval Flow Scan)).
Qed.

Theorem address_mark_data x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->mapped x ->
(field=QfT.Ysz \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key /\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->P call ->P z.
Proof.
intros Sub Rec M Cases(key & Name & Fit & Query)En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R /\YbA s msg in
scan call ->scan z).
{ intros R Inc scan((Old & Cat) & Sep).
assert(Q:Yb5 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(YeOi x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len(Sub b len Own))M Cases(ex_intro _ key(conj Name Q))En Eval Flow
(conj(conj Old Cat)Sep))as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog)Ix). }
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(YA0 x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z(Some false) (Build_record_table 8 20 24 32)dst actual(n2w 1)v M Rec Sub
ltac:(left;reflexivity)ltac:(split;discriminate)Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z(Some true)YaC dst actual(n2w 1)v M Rec Sub
ltac:(apply in_or_app;right;now left)I Slot D K V Eval Post Seed).
Qed.

Theorem read_phase_query(en u a:S)q f args p ls rt tab:
mapped en ->YD en ev ->YG ev ->Yj en ev 112=Word msg ->
Ysb en msg bs ->dispatch_phase msg addresses ev en owns q f u ->
(forall b len,base b len ->owns b len) ->
Yyh f=true ->f<>strlit "compute_jumpdests" ->YJ q f args ->
reached YaF en q u ->QJ.entry_call u f args p ls rt ->
reached p(set_locals ls(dec_clock u))(YkU tab)a ->
(tab=QfT.Ysz \/tab=block_reads) ->
exists key,Ya a(strlit "addr")key /\Yb5 20 owns key.
Proof.
intros M A Rec Link Cells[(_ & Outer)|(key & top & mid & Ext & Mark & Path & At & Word & Al & Size & _)]Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(Yca en ev _ M Rec);[lia|reflexivity]).
pose proof(Yb4Z en u ev msg bs q f args(proj1 M)A Dom Link Cells V Here)as Cold.
change(Yb6q q=false)in Cold;unfold Y00 in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:YWz q=true)by(destruct(YWz q);auto;discriminate).
destruct(YdNr en u a ev msg bs q f args p ls rt tab(proj1 M)A Dom Link Cells V Here Primary Enter Inside Read)
as(key & Named & Lo & Hi).
exists key;split;[exact Named|refine(YdFk bs key owns _ Lo Hi)].
apply Sub;left;apply Ykg.
- rewrite Ext;exists key;exact(YfGS mid u a q f args p ls rt key top addresses tab
(proj1(path_mapped _ _ _ _ M Path))Al Size Word At Writer Mark Here Enter Inside Read).
Qed.

Theorem warm_phase_data(en u z:S)q args p ls rt o lower:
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
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms
(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)T K Val Exec Old _ _).
+ assert(EvMid:YD mid ev).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Ya3c mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot).
+ rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrT key top addresses Al Size)].
Qed.
End Storage.
End QS0.

Module QaNE.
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

Import QAw QCc QaFX Qarb Qes Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QZ QdZ.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem witness_data input ctxt s0 k lower after depth en(s t:S)r:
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
((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)).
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
End QaNE.

Module QaIZ.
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

Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem storage_data(s t:S):
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W(((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Yma w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YhY s bs tx msg fence first owns _ Tables
(YhY s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).
set(key:=YE bs)in *;assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:Yah bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(YaQY s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M(conj Full Cat)
(or_intror(conj eq_refl(conj eq_refl Size)))Low ltac:(lia) (or_introl O)G D B W). }
destruct Frame as(New & NewCat).
split.
- split.
+ exact(conj(Yd4 t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)NewCat).
+ refine(YcCB s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix
Ord Size G D B W).
exact(conj(Yd4 s bs tx msg fence first owns _ Sub Tables)Cat).
- split.
+ destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:Yb7 t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t w bs lo hi(Yv item)Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:YaA t w item).
{ exists h;split;[unfold Yo;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(Yh4 s t h h w item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Reg C;apply W;unfold YA in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg);[left|right];lia]. }
split.
* exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd4 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
* exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd4 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
+ split.
* split.
-- refine(YDb s t tx fence Storage D ltac:(now rewrite G)_);intros;apply W;right;lia.
-- exists bound;split;[unfold Yo;now rewrite G|].
apply(YVK s t tx bound Acct D B).
++ unfold Yj;apply W;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
++ intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Bind Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Avoid).
assert(Same:q=r).
{ apply(Ya6 s h bound q r Rq(YaO s bound r Ready)).
change(Yj s tx 16=Word(Yv q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
* assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->Yj t a j=Yj s a j).
{ intros;unfold Yj;apply W;right;rewrite Yq by lia;lia. }
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite(Eq ev 112 ltac:(lia)ltac:(lia)),(Eq msg 16 ltac:(lia)ltac:(lia)),(Eq msg 32 ltac:(lia)ltac:(lia));auto.
Qed.

Definition read_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(YkU tab)u ->
YJ(YkU tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem storage_data_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
read_set_sites lower body call ->
account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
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
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(YcG x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.
End QaIZ.

Module QTZ.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap(en x z:S)site args body ls rt r:
mapped en ->Yf0 en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached YaF en site x ->YJ site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow((Gr & Ix) & (Cold & Cache) & Fields).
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
End QTZ.

Module QPE.
Import Qag.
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
Import QaA QgD Qas QY QT Qdd QdI QbOc Qa4d Qbr0 Qc5 QbC Qj7 Qan QZ Qap Qbxj QbKF Qko Qak Qbg QaE Qaj QaD QbK QaV QQ QeV Qmc Qab Qai Qbq Qdp Qbn Qd7 QdW Q3B Qaf Qao QJ QbPv Qac QAv Qb5i QbPX QW1 QcU Qic Qarc QhK Q7X QbYY QXv Qaa QN Qaq QG Qad Qbo QkD Qam QatN QdZ QcC.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import QrF QaHG Qno QpP Q83 QlV QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.


Import QCc QRV QrE QD6 QbT Qbm QamX Qad Qae.
Import alignment.
Import lemmas.

Theorem YbRQ(s en after:S)bs pl rows n bo arr tx log buf msg fence first packet stop h
frame sender target(owns:word 64->N->Prop):
YmE s bs pl rows n bo arr tx log buf msg fence first ->
Y7s s bs tx fence ->storage_before s tx fence ->
Yj s msg 16=Word sender ->aligned 3 sender ->owns sender 24 ->
Yj s msg 32=Word target ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->YZ en bs tx msg fence first owns ->
table_heap_frame en after h h ->Yj after frame 112=Word msg ->
transfer_fields after msg tx fence frame owns.
Proof.
intros(world & item & _ & _ & _ & _ & G)Cold Storage Sender Al Owned Dest Low High Sub Heap Tables HF Link.
pose proof(table_heap_before _ _ _ _ Heap)as Ptr.
assert(Rows:commit_rows s tx fence).
{ split;[exact Storage|exists packet;split;[exact Ptr|]].
exact(YNH s bs tx msg fence first _ fence packet G Ptr
(Yhok s bs tx fence Cold)). }
pose proof(Ykg bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)as Prefix.
pose proof(YNQ s en bs tx msg fence first _ packet stop G(or_introl Prefix)Heap Rows)as Next.
split;[exact(YNQ en after bs tx msg fence first owns h h Tables(Sub _ _ Prefix)HF Next)|].
pose proof G as(h0 & _ & _ & _ & P & _ & _ & _ & _ & _ & MG & FH & _).
pose proof(eq_trans(eq_sym P)Ptr)as E;injection E as ->.
pose proof Tables as(h1 & _ & _ & _ & P1 & _ & _ & BT & _ & _ & MF & F1 & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym P1)(table_heap_before _ _ _ _ HF))as E1;injection E1 as ->.
assert(Keep:forall off,off<=32 ->Yj after msg off=Yj s msg off).
{ intros off Bound;unfold Yj;rewrite(table_older_words _ _ _ _ HF);[apply(table_older_words _ _ _ _ Heap)|];
rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[exact Link|split].
- exists sender;rewrite Keep by lia;split;[exact Sender|].
pose proof(Fit sender 24 Owned);pose proof(w2n_lt h).
split;[lia|intros a(j & J & ->);exists sender,24;split;[exact Owned|]].
unfold YA;rewrite(Ynn sender 20 j)by lia.
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n sender)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n sender+j)8 ltac:(lia));pose proof(N.mod_lt(w2n sender+j)8 ltac:(lia));lia.
- exists target;rewrite Keep by lia;split;[exact Dest|].
pose proof(w2n_lt tx);split;[lia|intros a A].
destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Low;lia)High ltac:(lia)a A)as(b & len & R & C).
exists b,len;exact(conj(Sub b len(or_introl R))C).
Qed.

Lemma YbAj(s t:S)bs tx msg fence first frame owns(extra:word 64->N->Prop):
YZ s bs tx msg fence first extra ->extra(n2w 88)(w2n bs+80-88) ->
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros Group Prefix Same Dom Byte(Rows & Link & Src & Dst).
pose proof(f_equal fst Same:memory t=memory s)as Mem.
pose proof(f_equal snd Same:globals t=globals s)as Gl.
pose proof Group as(h & _ & _ & _ & Ptr & A & Cap & _).
split.
- refine(YNQ s t bs tx msg fence first extra h h Group Prefix _ Rows).
constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem].
- unfold Yj in *;rewrite Mem;auto.
Qed.
End QPE.

Module Qbqb.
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
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QaM0 QeL Qv5 Q07 QkG QXv QlK Qko Qaf Qc5 Qd7 QeV Qcr Qbv.
Import QcbU Qeg QaW6 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgiU input ctxt s0 k p z r child rec floor lower bs pl rows n bo arr tx log builder msg fence first(a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YG child ->
scratchStart<=w2n floor ->YgE p child floor ->
evaluate(prologue,p)=(r,z) ->lower<=clock z ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
Ybt1 p lower child rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "emit_transfer_log").
Proof.
intros D start Root Fr Lo Fresh Run Time Protect site args x body ls rt v y Here At Enter Body Good Low Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(F:YgE x child floor).
{ apply(YtZ p x child floor Fr Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u arg bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u arg bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root At))as C.
destruct(YcG x y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(Fn:body=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst body.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YjtX input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b D M
(Yn _ _ _ _ _ _ Root Visit)Fr Lo F
(Yix x(set_locals ls(dec_clock x))child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Prev)Body).
Qed.
End Qbqb.

Module Qc75.
Import Qb48 QaEM Qig Qew QbM QcU QaA.
Import Qv1 QdM.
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
Import QIQ QaPh QyV QMx QacN Qas QcA Qah Qcr Qau Qc5 Qan Qap QaE Qaj Qcu QaD QfE QQ QhN QQN QdW Qaf Qao QJ Qbv Qiv Qsh Qaa QN QdY QG QlK.
Import Qv1 QdM.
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
Import QIQ QaFT QaCL QyV QaM0 QMx QaNs Qas QeL QT Qah Qcr Qc5 Qj7 QZ Qap Qko QaE Qaj QaD QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag Qiv Qw4 Qsh QXv Qaa QN QdY QG QlK.
Open Scope N_scope.
Import QoC Ql0 Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qbo Qad Qae.
Theorem YfyH input ctxt s0 k(x y:S)child floor rv hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
Yo x hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
exists top,table_heap_frame x y hp top /\
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals y)key=FLOOKUP(globals x)key).
Proof.
intros D start M Reach Fr Ev Lo Fresh Ptr Al Lim Run.
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Below.
refine(YXr input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
assert(All:forall key,List.In key YqZ ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(Yao _ _ Cl(Yh guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run)).
exists top;split.
- constructor;try assumption;apply All;cbn;tauto.
- intros name[<-|[<-|[<-|[]]]].
+ apply All;cbn;tauto.
+ refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
End Qc75.

Module QSE.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo QjQ Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 QaL Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import Qbqb QaW6 QSL Qar Qas.
Import Qec Qc75 QUm Qfm Qb49 QXv QlK Qcr QaV Qbo Qad Qae QbM Qa7i QbgP.
Import HostMemory.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YanI input ctxt s0 k cut x en r fin ev rec(Reg:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start cut ->
cut<=clock x ->reached QG.entry_call start Ycq x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
(forall s,Reg s ->exists hp,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
(forall s t hp top,mapped s ->table_heap_frame s t hp top ->
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->
YY7 Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run Flow TimeFin Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters & Auth & Raw & _).

assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YaQp input ctxt s0 k x cut D U P(YiU _ _ Setters) (proj1 Auth)Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(YbMl input ctxt s0 k x cut D U P(YiU _ _ Setters) (proj1 Auth)Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvO;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgE en ev(rec+n2w 16)%w).
{ apply(YtZ x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ybau start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->Yw2 en cell).
{ intros cell Later.
destruct(classic(YiL en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yaor en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(YasI en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->YdS(w2n w)(globals en) ->Yw2 en w).
{ exact(Raw x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:YgE caller ev(rec+n2w 16)%w).
{ apply(YtZ en caller ev _ Fr FreshEn).
intros w Later.
refine(YYA input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YN _ _ Ce _ _ Hit)as C.
assert(A:YD caller ev).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcG caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(B:body=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp & PtrH & Al & Cap).
destruct(YfyH input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A
ltac:(lia)F PtrH Al Cap Body)as(top & Framed & Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.
End QSE.

Module QRQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QU QZ Qap QaE QQ QaMQ QdH Qai QAE QJ Qub Qov QaR QG Qad QcC.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YeQ2 {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
owns fence(w2n first-w2n fence) ->
YZ h bs tx msg fence first owns ->
Yau h ->Yau t.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat.
destruct(Ybhe start h t lower child msg rv Yxv registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof Heat as(hp & old & fresh & warm & Ptr & Al & High & _ & _ & Low & MsgEnd & End & _).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YdLI h t bs tx msg fence first hp hp owns fence(w2n first-w2n fence)
Heat Ptr Top(N.le_refl _) (N.le_refl _) (or_introl Region)_ _ Dom Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;apply Words.
+ change(w2n hp<=scratchStart)in High;lia.
+ intros ->;rewrite Yq in Off by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QRQ.

Module Qy5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QbM QY Qkj QU QbC QhX Qaj Qfn QQ Qfc QyY QOS Qab Qai QaDL QJ Q2t Qub QcU Qic Qagy Qes QhK Qcx Qft Qaa QaR QG QdE Qad Qbo QDL QcC QD6.
Open Scope N_scope.

Definition Yb6d {F}(after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns :=
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA after msg) /\
w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg /\(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) /\
Ysb after msg bs /\YOT after msg stop.

Definition YeQ8 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=
forall after last frame packet stop,
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Ylw after frame ->Yj after frame 112=panSem.Word msg ->
Yc8 after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
Yb6d after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->
registered last ->Yau after ->Yau last.

Theorem YgCG input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall site ls msg tx log buf dir floor fence first base watch,
(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->YaE3 site bs pl rows n bo arr tx log buf ws dir floor fence ->YLR site msg fence first ->Ysb site msg bs ->

YeQ8 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->
YbvX start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch ArrTx Seed Warm Recipient Tail en mid frame packet stop owns registered
Origin Root Run Cut Name MsgEnd Span Prefix SavedKeys(Group & Catalog)Final Links.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(YcH _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yc2E input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yax after msg packet).
{ destruct Origin as(originSite & originLs & ret & R & E & V & T & Local & Heap & To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YgJ en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(AfterLinks:Yau after).
{ destruct Frame as[H T A S B G Dom Byte Keep].
refine(YaJh en after bs tx msg fence first hp hp owns hp 0 Group H T
(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _ Links).
intros x Bound _;exact(Keep x Bound). }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Prefix;constructor;assumption).
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yae false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Keys;cbn;tauto. }
destruct(YbmT site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame(fun key I=>SavedKeys key(or_intror(or_intror I)))Names2(proj1 After)PacketOwned)as(Scan & Pl & Bo).
pose proof(YagR site en msg bs packet stop Recipient SiteFrame MsgEnd)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yo in HpStop,Before;rewrite HpStop in Before;injection Before as <-.
pose proof(YagR en after msg bs stop stop InEn Frame ltac:(lia))as InAfter.
pose proof(Ybmv site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yafe site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yafe en after msg stop stop EntryHead Frame)as AfterHead.
apply(Yb8 last mid Exit).
refine(Tail after last frame packet stop OriginAfter
(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link
(Handles(Y80 en bs tx msg fence first owns Group))MsgEnd Span After(conj Scan(conj Pl(conj Bo(conj ArrTx(conj InAfter AfterHead)))))_ AfterLinks).
exact(YfV mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)Final).
Qed.
End Qy5.

Module QWg.
Import QaCS QaEM QmO Qab.
Import Qv1 QdM.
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
Import Qig QT Qah QeO QfF Qce QZ QbF Qap QaE QaD QbK QaV QQ QdW QJ Qac Qof Qiv Qw4 Qsh Qni QN Qaer QmS QwQ Qad.
Open Scope N_scope.
Import QoC Ql0 Qar.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QEJ Qa2 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis YaKD:forall x y,Yl y=Yl x ->Step x ->Step y.
Hypothesis YbzB:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k(strlit "ws"::YqA) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma Ydlu(s t:S)ev rec ret:
mapped s ->Ybd s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Step z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YaKD z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(YsT st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
apply(YaKD u before Res).
refine(YbzB st u Mst D Byte _(fun a Bound=>Words a ltac:(lia))
(YaKD z st Hst(Keep en z _ Site Entry B eq_refl))).
intros k[<-|K].
+ exact(YbD(strlit "ws")_(Ybw(strlit "ws")5)Ymd
ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+ apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R & Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(YIT _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(YaKD last t End).
refine(YbzB before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(Yl before)).
destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- rewrite S0;exact(YP _ _ _ _ B Men).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
rewrite Res;apply(YP _ _ _ _ Hand).
change(mapped(Yl handler));rewrite S0;exact(YP _ _ _ _ B Men).
Qed.
End Start.
End QWg.

Module QTO.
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


Import Qtf QaMQ QaTT.
Local Definition handler_cache_keys:=map strlit["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)Yw7)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_cache_return(start h t:S)lower child msg rv bs arr tx fence first packet:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables).
destruct(Ybhe start h t lower child msg rv handler_cache_keys handler_cache_keys_ok
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yrp h t world bs lo hi(Yv item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yh4 h t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(Ykw h hp world item Low Ready b len Reg)as Fit.
unfold YA in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YS in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(Ybkp h t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)
Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End QTO.

Module Qaa7.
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
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_cache_same(s t:S):
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte((Group & Cat) & Cold & Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat)Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl)Cold Cache).
Qed.

Lemma live_child_older:
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k(strlit "ws"::YqA) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem((Group & Cat) & Cold & Cache).
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M
(conj Group Cat)Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr
(Keys _(or_introl eq_refl))Cold Cache).
Qed.

Lemma fields_same(s t:S)frame:
live_child_cache s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_ & (world & item & _ & _ & _ & _ & Group) & _).
exact(YbAj s t bs tx msg fence first frame owns _ Group
(or_introl(Ykg _ _ _ _ _ _ _ _ _ _ _))).
Qed.

Definition prepared_cache_sites(post:S) (frame:word 64):=
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Done finish).

Lemma live_child_frame(x y:S):
Yl y=Yl x ->live_child_cache x -> live_child_cache y.
Proof.
intros Frame(Reg & Cold & Cache).
exact(conj(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg)
(conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold)
(process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.

Theorem prepared_post_return(Post:S->Prop)input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->YbH bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start prepared post ->lower<=clock last ->YD post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev(Reg & Cold & Cache)Fields PostFrame DriveSite.
destruct(YcH _ _ _ U P)as(U' & P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(YbjE input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)
D)as Step.
rewrite <-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)
as(launch & en & mid & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & Link & Geometry & Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL & PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(Yn _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(Yn _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(YaN _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(YjC en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp & os & fs & ws0 & Ptr & Align & High & _).
destruct(Y8F en mid frame rec rv hp(strlit "ws"::YqA)
ltac:(vm_compute;reflexivity)ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm)
(process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
refine(Ydlu live_child_cache live_child_frame(live_child_older Owned Room)
en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(YaN _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:YD u frame).
{ unfold YD;rewrite(f_equal(@globals 64 _)Same:globals u=globals en);exact EvEn. }
assert(Slot:Yj u frame 112=Yj post frame 112).
{ exact(eq_trans(f_equal(fun z=>Yj z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
post launch u h frame(conj Reg(conj Cold Cache))HF(eq_trans Same In)Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u frame lower(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp
(Yn _ _ _ _ _ _ Earlier(Yn _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u lower D Eq U P(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtStart)Site)O
(fun z0 R=>JournalAt z0(Yn _ _ _ _ _ _ AtStart(Yn _ _ _ _ _ _ Site R)))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u frame lower D)as StepDispatch.
rewrite <-Eq in StepDispatch.
pose proof(StepDispatch(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtStart)Site)
ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
refine(Yami live_child_cache u z r lower _(path_mapped _ _ _ _ Me Site)
LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+ intros x y Mx(Gl & Dom & Byte & Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+ assert(Tlaunch:lower<=clock launch).
{ pose proof(YaN _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(Ycq,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite <-(f_equal(@globals 64 _)In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-(f_equal(@globals 64 _)In:globals en=globals launch);exact Name).
pose proof(YanI input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite <-Eq in Emit.
refine(Emit U P Seeds Tlaunch(Yn _ _ _ _ _ _ Root Visit)Evx Curx
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtStart)Site) (eq_trans Same In)
Body Finished ltac:(lia)_ _).
* intros y((Group & _) & _).
destruct Group as(hp & os & fs & ws0 & Ptr & Align & High & _);exists hp;auto.
* intros x y hp top Mx Framed Keys(Registered & ColdX & CacheX).
split.
-- refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
Qed.

Theorem prepared_cache_return input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->YbH bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start prepared post ->lower<=clock last ->YD post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return(fun x=>Done x)input ctxt s0 k post last frame
D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields
(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)Sites).
Qed.

Definition prepared_data(s:S)frame(raised:bool):=
live_child_cache s /\(raised=false ->transfer_fields s msg tx fence frame owns).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yag
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Definition depth_cache_sites(after:S) (frame:word 64):=
(forall depth,reached Yax after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj depth msg 8=Word te /\Yj depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->Data frame call ->Data frame y) /\
(forall depth en,reached Yax after YaX depth ->
Yx depth=Yx after ->reached YaX depth YaF en ->
YD en frame ->Data frame en ->
Ysb en msg bs /\
forall gate,reached YaF en Yy6 gate ->Data frame gate ->YaqV gate frame msg).

Lemma depth_cache_return input ctxt s0 k(after depth finish:S)frame raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YD after frame ->mapped depth ->
reached Yax after YaX depth ->Yx depth=Yx after ->
evaluate(YaX,depth)=(Ydq raised v,finish) ->
lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->
owns fence(w2n first-w2n fence) ->Scan depth ->
(forall en,reached YaX depth YaF en ->Yf0 en(frame+n2w 112)%w) ->
depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order(Auth & Plain).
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
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te & Env & Zero).
pose proof(YafO depth x frame msg te site(proj1 M)Ev Dom(proj1(proj2 F))Env Zero Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbQ YaX depth site x _ args YaF ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient & Warm).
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

Definition child_cache_sites(after last:S) (frame:word 64):=
depth_cache_sites after frame /\
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live_child_cache post ->prepared_cache_sites post frame) /\
(forall handler done,reached Yax after YjZ handler ->
evaluate(YjZ,handler)=(Some(panSem.Return(ValWord frame)),done) ->
lower<=clock done ->Ya handler(strlit "msg")msg ->YD handler frame ->
YaZL after handler msg ->~Yzg handler ->
~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0)) ->live_child_cache handler ->
forall depth finish v,reached Yax after YaX depth ->
Yx depth=Yx after ->
mapped depth ->YD depth frame ->YG frame ->YdJ frame ->
Data frame depth ->evaluate(YaX,depth)=(Ydq true v,finish) ->
lower<=clock finish ->Yl handler=Yl finish ->
(forall en,reached YaX depth YaF en ->Yf0 en(frame+n2w 112)%w) ->Done done).

Theorem child_cache_return input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->YbH bs tx log bo arr floor ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall z,reached Yax after(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->Yj after frame 112=Word msg ->
mapped after ->Ya after(strlit "msg")msg ->YD after frame ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT(DepthSite & PreparedSites & HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YD post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(Yn _ _ _ _ _ _ To R)) (Yn _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live Inputs(PreparedSites post To Ev Ac Live)). }
destruct(Ybkr after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold YD;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(child_cache_same after post Owned Room Ma Same(YbN _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)Initial).
+ exact(fields_same after post frame Initial Same(YbN _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At)Fields).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbN _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaN _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached YaX depth YaF en ->Yf0 en(frame+n2w 112)%w).
{ intros en Hit.
destruct(YcH _ _ _ U P)as(Up & Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(Yue start after depth en lower frame _ M0 _ Up Pp
(Yn _ _ _ _ _ _ Root Prep)_ Layout0 To Eq Hit _).
- rewrite Init;exact(Qau.Yad _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_ & High & _);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold YbH in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early(proj1(proj2(proj2(proj2 Geo))))U P BA(proj2(proj2(proj2(proj2 Geo))))AB BT Layout0 Active Md Depth Eq Body ltac:(lia)
(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same after depth frame Initial Eq Dom Byte Fields)Region
(Yyt after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit)Order DepthSite)as(Gf & Ff).
assert(Live:YD finish frame).
{ unfold YD;rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
pose proof(YaN _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YD handler frame)by(unfold YD;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(Yzg handler))as[Yes|No].
* destruct(YcH _ _ _ U P)as(Up & Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M _ Up Sp(Yn _ _ _ _ _ _ Root Entry)_ Rec L N Yes Handler(proj2(proj2 Current))).
-- rewrite Init;exact(Yad _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
* assert(Auth:~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 Md);apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(Yaq1 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact Active|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia)N L SavedBank No Auth Current depth finish v
Depth Eq Md _ Rec _ _ Body ltac:(lia)Same Order).
-- unfold YD;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply YkS;rewrite <-(proj2 Md);apply(Yca depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(Yyt after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit)
(conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial))
(fields_same after depth frame Initial Eq Dom Byte Fields))).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold YD;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(child_cache_same finish post Owned Room(YP _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbN _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
refine(fields_same finish post frame Gf Same _ _(Ff eq_refl)).
-- rewrite Df,Dom;exact(YbN _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qaa7.

Module QaJ0.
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
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma cache_root_finish(s t:S):
mapped s ->evaluate(YoH,s)=(None,t) ->G s ->G t.
Proof.
intros M Run(Reg & Cold & Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)YoH=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoH,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YMG _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap
(Keys(strlit "ws")eq_refl)Cold Cache).
Qed.

Theorem ordinary_cache_active(s t:S)rv:
mapped s ->G s ->(~Yy1 s ->~YzB s ->Done t) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(YaQ YI driver s)as(k & Work).
destruct(classic(Yy1 s))as[Stopped|More].
{ destruct(proj2(YbY8 s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root(Same s ep E Initial))))). }
destruct(classic(YzB s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(Yb3w s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body(Re & Cold & Cache).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YD en ev)by(change(YD(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybd en)by(change(Ybd(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(YsT en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(YgJ en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(Yao _ _(proj1 ws_pointer_after_init) (Ymd,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
End Driver.
End QaJ0.

Module Q5I.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ QG.

Open Scope N_scope.

 
Lemma YfDo {F} p(s : state 64 F)q(u : state 64 F)t :
child_run p s q u ->
evaluate(q,u) = (Some panSem.TimeOut,t) ->
fst(evaluate(p,s)) = Some panSem.TimeOut.
Proof.
intros Edge;destruct Edge;intro Timeout.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H,H0.
change(evaluate(p,set_locals(locals s |+ (x,val))s) =
(Some panSem.TimeOut,t))in Timeout.
rewrite(proj2(bool_decide_spec _)eq_refl). rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
assert(Fix : fix_clock s(None,u) = (None,u))by(rewrite <- H;apply fix_clock_evaluate).
rewrite Fix,Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord]in *.
change(evaluate(if negb(bool_decide(w = n2w 0))then p else q,s) =
(Some panSem.TimeOut,t))in Timeout.
destruct(negb(bool_decide(w = n2w 0)));rewrite Timeout;reflexivity.
- destruct H as(vs & Args & Lookup & Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- destruct H as(vs & Args & Lookup & Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord].
destruct(negb(bool_decide(w = n2w 0)))eqn:Nonzero; [|apply negb_false_iff in Nonzero;apply bool_decide_spec in Nonzero;contradiction].
rewrite(proj2(N.eqb_neq _ _)H1),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord].
destruct(negb(bool_decide(w = n2w 0)))eqn:Nonzero; [|apply negb_false_iff in Nonzero;apply bool_decide_spec in Nonzero;contradiction].
rewrite(proj2(N.eqb_neq _ _)H1),H2.
assert(Fix : fix_clock(dec_clock s) (r,u) = (r,u))by(rewrite <- H2;apply fix_clock_evaluate).
rewrite Fix. destruct H3 as[E|E];rewrite E;rewrite Timeout;reflexivity.
- destruct H as(vs & Args & Lookup & Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite H0. rewrite H1,H2.
destruct(is_valid_value s Local key exn)eqn:Valid; [|discriminate].
rewrite(proj2(bool_decide_spec _)eq_refl), (proj2(bool_decide_spec _)eq_refl),Timeout. reflexivity.
- destruct H as(vs & Args & Lookup & Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite H0. rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
rewrite Timeout. reflexivity.
Qed.

Theorem YgMk {F} root(start : state 64 F)p(s : state 64 F) :
reached root start p s ->
forall t,evaluate(p,s) = (Some panSem.TimeOut,t) ->
fst(evaluate(root,start)) = Some panSem.TimeOut.
Proof.
intros Path;induction Path;intros t Timeout; [exact(f_equal fst Timeout)|].
pose proof(@YfDo F p s q u t H Timeout)as ParentTimeout.
destruct(evaluate(p,s))as[r z]eqn:Parent;cbn in ParentTimeout.
subst r. eapply IHPath. reflexivity.
Qed.

Lemma Yc97 r out :
YWV r out -> r <> Some panSem.TimeOut.
Proof.
unfold YWV. destruct r as[[| | | | value | tag value | event] |];
simpl;intros Outcome Timeout;try contradiction;discriminate Timeout.
Qed.
End Q5I.

Module Qa52.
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


Import QiH Q5I.

Import QaRe Q43 QiT QaK Qca Qak Qdi QAa QbE Qoc.
Lemma Yc6w {F}(head x b last:state 64 F)pc rv lower(Live:state 64 F->Prop):
let a:=Ybj(Ya2(dec_clock x))pc in
let z:=Yjq(dec_clock x)b pc in
evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->
QbE.driver_prefix head x ->live_history Live head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,z) ->
evaluate(Yz,a)=(None,b) ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
(forall j,~YbM(dec_clock x)z j) ->
Ywf Live head a b lower.
Proof.
intros a z Driver Limit Past History On Step Call Pc NC.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,Yjq.
do 3(rewrite Ycq3 by discriminate).
rewrite(YajK(strlit "go")Yz eq_refl _ _ _ Call Logic.I).
unfold a;cbn[Ybj Ya2 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).

destruct(YeF _ On)as(w & Test & NZ & Cl).
assert(Path:reached driver head Ycc z).
{ eapply reached_child;[exact(Ycf head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Ycc,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Ycc;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(YgMk _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YBe _ _ _ _ Next)as Bound.
destruct(evaluate(YU,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
assert(Again:Yal Yap z=true).
{ unfold Yal;rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(proj2(N.eqb_neq _ _)Pos);reflexivity. }
assert(High:lower<clock z)by lia.
exists x,pc;exact(conj Past(conj History(conj On(conj Step(conj Again(conj High(conj eq_refl(conj Pc NC)))))))).
Qed.

Lemma YgWE {F}(Live:state 64 F->Prop)head a b lower:
Ywf Live head a b lower ->lower+1<=clock b.
Proof.
intros(x & pc & _ & _ & _ & _ & _ & High & _);change(lower<clock b)in High;lia.
Qed.
End Qa52.

Module Qaya.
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
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_sites(s:S) :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx G s a lower ->G a ->
(Ya b(strlit "go")(n2w 0) /\Done b) \/G b) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~(Yer a op /\Yce a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
Ywf G s a b lower ->Ydx G s a lower ->G a ->G b).

Theorem ordinary_cache_return(s t:S)rv:
mapped s ->G s ->(~Yy1 s ->~YzB s ->ordinary_cache_sites s) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish & Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,Yl y=Yl x ->Done x ->Done y)
by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(YeyI G(fun x=>Done x)s t rv lower Lf Gf Init(proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j(pre & Prefix & History & On0 & ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YeF _ On0)as(w & _ & _ & Pos);lia. }
destruct(YaOu driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done0 & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- assert(Origin:Ydx G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop & Z)|Next].
+ split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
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
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qaya.

Module QbiG.
Import QXp.
Import Qcb0 Qf3.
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


Import Qtf QaMQ QaTT.
Import Qas QT QdI QQO QG7 QuV QaV QQ Qab Qd7 Qao QJ QaFq QaOM Qabi QcU QN Qaq Qad Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.

Import QasL QalQ Qb9 Qaoq QaS Qpa QOx Qaf8.

Import Qafm QaIu QL5 Qno Qig.
Theorem restore_ordinary_cache_clear(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->Yau s ->YbH bs tx log bo arr floor ->
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YPF(w2n tx)prior ->cache_journal_clear s bs arr tx log ->
evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear t bs arr tx log /\
(forall w q,YaA s w q ->YaA t w q) /\
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit(world & item & Gaps & Place & Cache & Sep & Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log /\ (forall w q,YaA s w q ->YaA t w q) /\
YmE t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C & W & Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w & next & owns & bytes & _ & _ & _ & _ & _ & Loc & Curr & _).
pose proof(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_state_restore,s)
(proj1 M)eq_refl _ _ Run)as Ws.
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Curr as(_top & _ & _ & _ & _ & Key & _).
pose proof Ready as(Key0 & (_ & Slot) & _ & Room & _).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(Y0i s t _ Run)as(last & W & _ & ->).
destruct(YJ2 s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YU7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_ & _ & _ & Reserve & Pass).
assert(Same:item=next).
{ apply(YaGD s(empty_locals last)w item next Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & Eq & Limit & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold YbH in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
rewrite(Yl8 s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
Yj(empty_locals last)b i=Yj s b i).
{ intros b i L U;unfold Yj.
refine(proj2(Pass w(w2n bs-w2n w) (fun _=>False)_ _ _
(QaOM.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)
msg fence first prior w(w2n bs-w2n w)Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(Yl8 s ht hp Ph Ptr);lia.
- unfold YA;rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(YdRI s last bs pl rows n bo arr tx log buf address msg fence first _ b len
(YU7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)
Tables(or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late)Pass count i h row0 J I Slot0 Hp
(YGK(empty_locals last)last h row0 eq_refl Ready0)Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last(empty_locals last)bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.

Theorem restore_ordinary_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->Yau s ->YbH bs tx log bo arr floor ->
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YPF(w2n tx)prior ->cache_journal_clear s bs arr tx log ->
evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.
End QbiG.

Module QaRm.
Import Qa52 QaHa QAa.
Import QbdM Qi0.
Import Qao.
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
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_branches(s:S) :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx G s a lower ->G a ->
(forall q args x body ls rt v z,reached Qep.epilogue_call a q x ->
YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->Yl call=Yl a ->G call ->G z) /\
(forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv a YfB ep ->
evaluate(YfB,ep)=(None,b) ->G ep ->G b)) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~(Yer a op /\Yce a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
Ywf G s a b lower ->Ydx G s a lower ->G a ->G b).

Lemma ordinary_cache_split(s:S):
mapped s ->ordinary_cache_branches s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M(Branches & Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore & Child).
destruct(YafT a b D E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(YdtV a ep G lower(proj1 Ma)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)
Restore Epi Time Ga)as Ge.
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- left;split;[exact(Yatr ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b(YP _ _ _ _ Epi Ma)Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.
End QaRm.

Module Qazt.
Import QbdM Qi0.
Import Qao.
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
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Import QaA QgD Qas QT QdI QbC QQO QG7 QuV QQ Qab Qd7 Qao QJ Qgp QaIY QaXc Qa0q QsC Qabi QcU Qic QN Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.
Import QbiG Qafm QaRm QaFq.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition replay_data(call:S):=
Yau call /\Yx0 call dir(w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,YjE call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).

Theorem ordinary_replay_call(call z:S)v:
mapped call ->
(forall b k,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
YbH bs tx log bo arr floor ->
evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
G call ->
(FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->
G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YaSp call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call(empty_locals call)eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links & Limit & Clear & address & Live).
destruct Gc as(R & Cold & Cache).
split.
+ pose proof(Ya4A bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
destruct(Y0i call z _ Ev)as(last & W & _ & ->).
destruct(Ya40 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)
as(addr & prior & Seed & Steps).
apply(YfV last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YcTr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+ destruct Live as(prior & Live & Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.
End Qazt.

Module Qc76.
Import QcC.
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
Import QaFi QasL QY QdI Qv2 QZ Qap Qk2 QmP QN Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).


Import QPb Qbl8 Qazt QAv Qafm Qno QcH Qf3 Qabi QuV Qas QgD QQ Qao QaG Qbo.

Lemma YgSS(x y:T)bs pl rows n bo arr tx log buf dir msg fence first floor:
mapped x ->YbH bs tx log bo arr floor ->
Yau x ->YmE x bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear x bs arr tx log ->
YaV3 bs pl rows n bo arr tx log buf dir msg fence first x ->
Yk5 x y ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first y.
Proof.
intros M Bounds Links(world & item & _ & Place & Cache & _ & Tables)Clear Start Op.
destruct(Ybsy bs pl rows n bo arr tx log buf dir msg fence first x y floor M Bounds Start Op)as(Limit & End).
destruct Op as(G & D & B & W).
destruct Bounds as(Before & After & Bo & Arr & _).
destruct Start as(_ & address & prior & Prev & Fit).
pose proof(YU7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Prev)as Live.
pose proof Live as(rn & _ & _ & N & Cap & _ & _ & (h & _ & _ & _ & H & Al & Max & _ & TL & MF & Fst & Limit0 & _) & _).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply W;change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YsY x y bs tx msg fence first _ h h Tables _ Links).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- refine(conj Limit(conj _ End)).
assert(New:YaA y world item).
{ destruct Cache as(top & P & A & Top & Low & C).
exists top;refine(conj _(conj A(conj Top(conj Low _)))).
- unfold Yo;now rewrite G.
- refine(Yh4 x y top top world item C(N.le_refl _)_ D B _);[now rewrite G|].
intros b len a R(_ & Hi);apply W.
pose proof(proj2(proj2(Ykw x top world item Low C b len R))).
change(w2n top<=scratchStart)in Top;lia. }
intros w row Cy _ b len Seg Up Late.
destruct(live_cache_unique y world item w row New Cy)as(-> & ->).
pose proof(Clear world item Cache Place b len Seg Up Late)as Sep.
intros count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as <-.
unfold Yo in Hp;rewrite G,H in Hp;injection Hp as <-.
rewrite(Yawo x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Region(Lo & Hi);symmetry;apply Keep;pose proof(YOw y h r c k Ready Region);lia.
+ intros(off & Io & S);apply NotTx;exists off;split;[exact Io|].
unfold Yj in S|-*;rewrite Keep;[exact S|].
rewrite Yq by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End Qc76.

Module QdIX.
Import QY.
Import QbdM Qi0.
Import Qao.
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
Import Qaa7 Qtf QrF Qig QMb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Import QaA QgD Qas QT QdI QbC QQO QG7 QuV QQ Qab Qd7 Qao QJ Qgp QaIY QaXc Qa0q QsC Qabi QcU Qic QN Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.
Import QbiG Qafm QaRm QaFq.

Import QXp Qh0 Qgp Qad Qno QcH QasL Qus QcMW QL5 Qtf Qbl8 QgD.
Import ListNotations.
Lemma cache_clear_same(x y:S)bs arr tx log:
Yl y=Yl x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:Yb7 x w bs).
{ change(Yb7(Yl x)w bs);rewrite <-E;exact Place. }
pose proof(Yqb y x w row Live(f_equal(fun s=>(memory s,globals s)) (eq_sym E))
(f_equal(@memaddrs 64 _) (eq_sym E))(f_equal(@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)E).
assert(M:memory y=memory x)by exact(f_equal(@memory 64 _)E).
unfold Yj in Slot,NotTx;unfold Yo in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp
(YGK y x hp r(eq_sym E)Ready)NotTx).
Qed.

Lemma epilogue_cache_clear(start a ep:S)bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:
mapped a ->Yau a ->YbH bs tx log bo arr floor ->
Yfm bs pl rows n bo arr tx log buf msg fence first a frames ->
Yx0 a dir(w2n tx) ->
YmE a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
cache_journal_clear ep bs arr tx log /\(forall w q,YaA a w q ->YaA ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(YdtV a ep(fun x=>cache_journal_clear x bs arr tx log /\
forall w q,YaA a w q ->YaA x w q)0(proj1 M)_ _ Epi(N.le_0_l _)
(conj(proj1(Yfbg a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E(C & Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(Yqb x y w q(Keep w q L) (f_equal(fun s=>(memory s,globals s))E)
(f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same(Clear & Keep).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
destruct(Yct4 a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)
as(Links & _ & _ & address & prior & Live & Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Mx Links Bounds Live Floor Clear Ev(process_exit_frame start a call bs arr tx msg fence first packet Same Exit)
(creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C & Transfer & _).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.
End QdIX.

Module QcMZ.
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
Import QgD Qas Qep QdI QQO QuV QQ Qac QaOM Qabi Qi0 QN Qaq Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QmO Qa1n QaGD QaS QbM Qa2 Qpa.

Import QaHy Qcj Qa8l Qap Qjq QY QaJp Qbl8 QJ ProtectedGlobal QU Qah Qew.
Import Qae QZ.
Lemma YesF {F}(en sn mid:state 64 F)child
bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):
mapped en ->YbH bs tx log bo arr floor ->
Yau en ->Ybf en child msg ->YG child ->
YaV3 bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
YeO dir(w2n arr+128) (w2n tx)owns en ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj sn child 160<>panSem.Word(n2w 0) ->evaluate(Yco,sn)=(None,mid) ->
Yj mid child 160<>panSem.Word(n2w 0) /\
YeO dir(w2n arr+128) (w2n tx)owns mid /\Ybf mid child msg.
Proof.
intros M Bounds Links Child Fr(_ & addr & prior & State & Floor)Sizes Read Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
destruct(YaNQ sn mid child Ms K C NZ Run)as(e & last & Fe & W & Fl).
pose proof(eq_trans Fe Eq)as Frame.
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Frame).
pose proof(Yb8 en e Frame Links)as Le.
pose proof(YHZ en e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Frame State)as Live.
pose proof(YU7 e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YJ2 e last bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_ & _ & Protected & _ & Pass).
split.
{ unfold Yj;rewrite(f_equal(@memory _ _)Fl:memory mid=memory last).
rewrite(proj1 Protected).
- rewrite(f_equal(@memory _ _)Fe:memory e=memory sn);exact NZ.
- change(w2n Yy)with scratchStart;destruct Fr as(L & Top & _).
rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
split.
2:{ exact(Ym7 last mid child msg(f_equal memory Fl)
(Ycqi e last bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child
Old Protected Pass Fr(Ym7 en e child msg(f_equal memory Frame)Child))). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _ & Tx & Fence & Msg & Fit & _) & _).
refine(YLf dir tx _ owns sn mid Ms(Ym8 _ _ _ _ en sn Eq Read)_ Dom Byte _ _ _).
- intros h Ptr.
assert(He:Yo e h)by(change(Yo(Yl e)h);now rewrite Fe).
unfold Yo in He,H;rewrite H in He;injection He as <-.
destruct(proj2(proj2(proj2 Protected)) (w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;split;[change(Yo(Yl mid)top);now rewrite Fl|exact G].
- refine(Yao(strlit "bal_accounts")YgW _(Yco,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(Yco,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- intros b len O _ End p Cell;destruct(Sizes b len O)as(L & Size).
assert(Below:forall q,Yo e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len
Live Floor Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End QcMZ.

Module QaT2.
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


Import Qah Qig.
Theorem YbDM {F}(en z:state 64 F)child hp err:
mapped en ->YD en child ->YG child ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
table_heap_frame en z hp hp /\
FLOOKUP(globals z)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals z)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") /\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Active Fr Ptr Al Max Run.
set(P:=fun x:state 64 F=>table_heap_frame en x hp hp /\
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts")).
assert(Init:P en).
{ split;[constructor;auto;lia|auto]. }
assert(Heap:forall x,P x ->exists p,Yo x p /\aligned 3 p /\w2n p<=w2n Yy).
{ intros x(Frame & _);destruct Frame;exists hp;auto. }
assert(Transfer:forall x y p,mapped x ->table_heap_frame x y p p ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y).
{ intros x y p Mx[X Y Ay By B T D E Keep]A I([U V _ _ B0 T0 D0 E0 Prior] & A0 & I0).
assert(Eq:p=hp)by(unfold Yo in X,V;rewrite X in V;now injection V).
subst p;split;[|exact(conj(eq_trans A A0)(eq_trans I I0))].
constructor;try assumption;try congruence.
intros a End;rewrite Keep,Prior by assumption;reflexivity. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq D E Px.
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as Gl.
pose proof Px as([_ Top _ _ _ _ _ _ _] & _).
apply(Transfer x y hp Mx);[constructor;[exact Top|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact E|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Px]. }
destruct(YcKU P child Fr Move Heap Transfer en z err M(conj Init Active)Run)as(Frame & A & I).
exact(conj Frame(conj A(conj I(Yao _ _(proj1 ws_pointer_after_init)
(Yh guestFn_create_finish,en)(proj1 M)eq_refl _ _ Run)))).
Qed.
End QaT2.

Module Qa3q.
Import Qad Qtf Qov QZ Qan.
Import Qae Qap Qay QaH.
Import QgW Qcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Qc5 QZe QMn Qcz Qa1 QbF Qap QaE QbK QaV Qbr QQ Ql5 QgR Qab QcO Qao QJ QaW Qbv Qac Qag QbHB QnF QcU Qaa QN QOC Qln QbU QcC.
Import Q8J Qis Qa3 QBT QQv Qba5.
Import QblT QauK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import Qbl1 QMf Q7a QG.
Import QT QU QAo Q63 Qbl2 Q6u Qbl3 Q6E Qd7 QOv.
Import extra.
Import Qaa7 Qtf QrF Qig QMb.
Import Qah Qbo Qov.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep(x y:S)hp:
mapped x ->Yo x hp ->memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
YatE x y ->step x y.
Proof.
intros M H Dom Byte Ws(Keys & Words) (Re & Cold & Cache).
pose proof(proj1 Re)as(top & os & fs & warm & Ptr & Al & Max & _).
assert(Eq:hp=top)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.

Lemma ordinary_scratch_step(p:prog 64)(x y en:S)o:
mapped en ->reached Qcz.finish_body en p x ->
YatE x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & _).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(Yao _ _(proj1 ws_pointer_after_init) (p,x) (proj1 Mx)
(proj1(Yam _ _(proj1 ws_pointer_after_init)Qcz.finish_body en p x(proj1 M)eq_refl At))_ _ E).
Qed.

Definition ordinary_finish_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
match Yy4 f with
|finish_other=>step call z
|finish_stack|finish_copy=>G call ->YM2 x f args
|_=>True end.

Theorem ordinary_finish_effects(en z:S)r:
mapped en ->Ybd en ->
(exists kid rec parent,YD en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\YG kid /\YG parent) ->
ordinary_finish_writers en ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry(kid & rec & parent & Active & Cur & Par & Fk & Fp)Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y /\G y /\Yx x=Yx y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcz.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaN _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qis.YvX Qcz.finish_body en P Qcz.finish_body).
{ refine(YcV6 Qcz.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx HostMemory.HostMemory)E)|exact(f_equal(@memaddrs 64 HostMemory.HostMemory)E)|exact(f_equal(@be 64 HostMemory.HostMemory)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
split.
2:{ destruct(YamQ en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(Yqg _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[YaoS]in H;destruct(Yi5 de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YT4 _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YalI _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(YBi _ _ _ _ _ _ _ Write).
rewrite(YafR x de k ev dst Off Ev Dst);cbn;split;[apply(Ypy ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YP _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YM2 x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(Yy4 f)eqn:Kind.
- left;unfold YM2;rewrite Kind;exact Logic.I.
- left;unfold YM2;rewrite Kind;exact(YamQ en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(Ydne f Kind)in Here;exact(YbGO en x site args Lex Here).
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body(set_locals ls(dec_clock x))y en o M Inside
(Yb2g x y f args body ls rt o Mx(Yqg _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.
End Qa3q.

Module Qa8L.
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

Import QaT2 QMf Qa3q QrF QMb Qah Qig.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Definition ordinary_publications(entry:S):=forall x fin hp len v,
reached(Yh guestFn_create_finish)entry(Yh guestFn_set_code)x ->
YWk bs tx msg fence first x ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
Yau x ->G x ->G fin.

Theorem ordinary_deposit(entry last:S)child r:
mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
YD entry child ->YG child ->
(forall v,r=Some(panSem.Return v) ->Yb6e entry bs tx msg fence first child /\Yau entry /\ordinary_publications entry) ->
evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time(Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm & key & Ch & Ms & Cell & Above & Held) & Links & Publish).
destruct(Ya6E entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YaON c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(YXx entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(Yadd entry c x child _ Fee Gl High)as(_ & Keep).
unfold Yj in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YWk bs tx msg fence first x).
{ destruct(YbLW entry bs tx msg fence first key Held)as(wide & Tables & Query).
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
End Qa8L.

Module Qc77.
Import Qay QaH.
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


Import Qtf QaMQ QaTT.
Import Qas QT QdI QQO QG7 QuV QaV QQ Qab Qd7 Qao QJ QaFq QaOM Qabi QcU QN Qaq Qad Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.

Import QasL QalQ Qb9 Qaoq QaS Qpa QOx Qaf8.

Import Qafm QaIu QL5 Qno Qig.
Import Qbf9 QgW Qcj Qf3 QaA.

Theorem ordinary_access_cache(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s h child ac sk ->Ybf s child msg ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run(world & item & Gaps & Place & Cache & Sep & Tables)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Loc & Live & Gap & Apart & Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=Yma w q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(YaQ YI(Yh guestFn_rollback_child_access)s)as(k & Eff).
destruct(YagV s t bs tx msg fence first X child h ac sk rv k
M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_ & New & Keep & _).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(YhY s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(YagV s t bs tx msg fence first Both child h ac sk rv k
M Ch Fr Access Links All(or_introl Bs)(or_introl Tx)(or_introl Msg)Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cache as(hp & Ptr & Al & Max & Low & Ready).
assert(Current:YaA t w q).
{ exists hp;split;[unfold Yo;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(Yh4 s t hp hp w q Ready(N.le_refl _) (Keys _)Dom Byte _)))).
intros b len a C A;exact(Keep b len a(or_intror C)A). }
assert(Placed:Yb7 t w bs).
{ destruct Place as(lo & hi & Minimum & Forest).
exists lo,hi;split;[exact Minimum|].
apply(YfyB s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj(or_intror Region)(conj MsgGap(conj(or_intror Owned)
(conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe & O);exact(conj Safe(or_intror O)).
Qed.
End Qc77.

Module Qcw5.
Import QU Qap QgW Qcj Qae.
Import QmO Qa5W QaD.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY QT Qa2 QZ QdL QQ Qbf9 QaH QbW Q63 QcU QakC QN Qaq Qar Qay QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.

Import QaOL.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem YgvT z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Ya call(strlit "child")ch ->YG ch ->
YeH call h ch ac sk ->Ybf call ch msg ->
YeO dir lo ceiling owns call ->
evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call ->reg z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links(p & parts & records & zones & ix & Ptr & Frozen & Span)Run(Tables & Catalog).
destruct(YaQ YI(Yh guestFn_rollback_child_access)call)as(k & Work).
destruct(YagV call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & Keep & _ & hp & old & fresh & Layout & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity. }
split;[exact Post|].
pose proof(proj1 Layout)as HP;unfold Yo in Ptr,HP;rewrite HP in Ptr;injection Ptr as <-.
refine(YbrU call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh[ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Frozen _).
- unfold Yo;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End Qcw5.

Module QcM0.
Import Qad Qtf Qov QZ Qan.
Import Qae Qap Qay QaH.
Import QgW Qcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Qc5 QZe QMn Qcz Qa1 QbF Qap QaE QbK QaV Qbr QQ Ql5 QgR Qab QcO Qao QJ QaW Qbv Qac Qag QbHB QnF QcU Qaa QN QOC Qln QbU QcC.
Import Q8J Qis Qa3 QBT QQv Qba5.
Import QblT QauK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import Qbl1 QMf Q7a QG.
Import QT QU QAo Q63 Qbl2 Q6u Qbl3 Q6E Qd7 QOv.
Import extra.
Import Qaa7 Qtf QrF Qig QMb.
Import Qah Qbo Qov.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Import QT Qn9 QU Qc5 QbF Qap QbfM QahF Qak QaE QaV QQ QUq QgR QaH Qd7 QbD QJ QaOL Qub Q6u QcU Q9Q Q7k QakC Qbf QN Qaq QtW Qay Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Import Qa3q.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case(call:S):=exists len cap,Ya call(strlit "n")len /\
eval call(Ya7(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0 /\w2n len<=w2n cap.

Lemma ordinary_retdata(x z:S)args body ls rt r ev:
mapped x ->YD x ev ->YG ev ->Ybd x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->
evaluate(body,call)=(r,z) ->Yaf r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow(Reg & Cold & Cache).
destruct Ew as(empty & Empty).
pose proof(proj1 Reg)as(hp & os & fs & warm & Layout).
change(YFq call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & Gr & _).
pose proof(YCH x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ym9(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QtW.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(Ye4 val Shape)as(len & ->).
destruct(YcG x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv & ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Ypy ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(decide(len=n2w 0))as[->|Nonzero].
+ destruct(Y48 call z ev empty rv Arg Ev Empty Run)as(Gl & W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room call z hp M Ptr Dom Byte _ _(conj Reg(conj Cold Cache))).
* now rewrite Gl.
* split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+ destruct(YBw call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _(ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(QbSl.Yb9f x _ _ ls rt(proj1 M)Enter)as(src & size & Args & _ & N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(Ya8L call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(YcnE call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=Y7P hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yo;now rewrite Keys,FLOOKUP_UPDATE|
unfold top,Y7P,Yaa;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
* refine(YgJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
* refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.
End QcM0.

Module QcM1.
Import Qad Qtf Qov QZ Qan.
Import Qae Qap Qay QaH.
Import QgW Qcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Qc5 QZe QMn Qcz Qa1 QbF Qap QaE QbK QaV Qbr QQ Ql5 QgR Qab QcO Qao QJ QaW Qbv Qac Qag QbHB QnF QcU Qaa QN QOC Qln QbU QcC.
Import Q8J Qis Qa3 QBT QQv Qba5.
Import QblT QauK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import Qbl1 QMf Q7a QG.
Import QT QU QAo Q63 Qbl2 Q6u Qbl3 Q6E Qd7 QOv.
Import extra.
Import Qaa7 Qtf QrF Qig QMb.
Import Qah Qbo Qov.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ0.
Import Qep QaPc QyC QiR Qh8 QIh Qaya QcQ Qlv.
Import Qa3q QcM0.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other(f:funname) (args:list(exp 64)) (call z:S) :=
if bool_decide(f=strlit "set_retdata")then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z
else if bool_decide(f=strlit "rollback_child_access")then
(~exists child,Ya call(strlit "child")child /\YHl(memory call)child 168 264 /\YHl(memory call)child 176 272) ->step call z
else if bool_decide(f=strlit "incorporate_child_on_success")then
forall parent,YD call parent ->YG parent ->~Yajv call parent ->step call z
else step call z.

Definition ordinary_heavy_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
match Yy4 f with
|finish_other=>ordinary_other f args call z
|finish_stack|finish_copy=>G call ->YM2 x f args
|_=>True end.

Theorem ordinary_writers_from_heavy(en:S):
mapped en ->Ybd en ->
(exists kid rec parent,YD en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\YG kid /\YG parent) ->
ordinary_heavy_writers en ->
ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty(kid & rec & parent & HeadActive & Cur & Par & Fk & Fp)Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(Yy4 f);try exact Site.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(YamQ en x site kid rec parent(proj1 M)HeadActive Cur Par Fk Fp Lex)as(ev & Active & Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room x z args body ls rt r ev Mx Active Placed(Yqg _ _ _ _ _ At Empty)Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+ apply bool_decide_spec in UndoAccess;subst f.
destruct(YcG x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
* destruct Matched as(child & Ch & Ac & St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside(Ycsn call z child rv Mx Ch Ac St Body)Body).
* exact(Site Different).
+ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(YcG x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yajv call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside(proj1(YbYl call z ev rv Mx Active Placed Zero Body))Body).
Qed.
End Driver.
End QcM1.

Module Qcc1.
Import QmO.
Import QgD QcC.
Import QsI.
Import Qa8L QblT.
Import Qak6 QG7 Qam.
Import Qazt QdI Qas QaA QbC.
Import Qc77 Qcw5 QccD Qcj QlT Qgp Qc5.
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
Import QcM1 QcM0 QrF QR5.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with(pub:S->Prop)(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Yy4 f=finish_other ->f<>strlit "set_retdata" ->
if bool_decide(f=strlit "rollback_child_access")then
(~exists kid,Ya call(strlit "child")kid /\YHl(memory call)kid 168 264 /\YHl(memory call)kid 176 272) ->
G call ->YeO dir(w2n arr+128) (w2n tx)owns call /\
(forall kid,YD en kid ->Ybf call kid msg)
else if bool_decide(f=strlit "incorporate_child_on_success")then
forall ev,YD call ev ->YG ev ->~Yajv call ev ->G call ->
G z
else if bool_decide(f=strlit "state_restore")then
G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first call
else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) ->
(forall kid rec,YD en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
YdLD en bs tx msg fence first kid rec) /\
Yau en /\pub call.

Definition ordinary_row_writers :=
ordinary_rows_with(ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Lemma ordinary_rows_resolve(pub:S->Prop) (en:S):
mapped en ->ordinary_rows_with pub en ->
(forall call,reached Qcz.finish_body en(Yh guestFn_create_finish)call ->pub call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec & Links & Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit(YbQc site _ args x _ ls rt Here Enter)).
Qed.

Definition ordinary_parent_layout(fin:S)child rec parent prev:=
YDX fin child rec parent prev /\Yj fin parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yj mid parent 216=panSem.Word(n2w 0)).

Lemma ordinary_writers_from_rows fin child rec parent prev:
(forall b k,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
YbH bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
ordinary_parent_layout fin child rec parent prev ->
ordinary_row_writers fin ->
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room(Facts & Zero & Creation)Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(Yy4 f)eqn:Kind;try exact Logic.I.
- pose proof(YehY _ Kind)as Name;subst f;intros _;unfold YM2;rewrite Kind.
destruct(YetI fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero)H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)
H34 H35 Lex Here)as(Parent & _ & Write).
exists parent;auto.
- pose proof(YehX _ Kind)as Name;subst f;intros _;unfold YM2;rewrite Kind.
exact(Ydvh x z args body ls rt r(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))Enter Eval End
(YdUy fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(YeNC f Allow Kind Other No)as Light.
unfold YaCa in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
destruct(YamQ fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z ev r Mx(Base _ _(or_intror(conj eq_refl eq_refl)))Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record & Links & Publish).
destruct(Ycvr fin x site args rec child bs tx msg fence first _ ls rt
(proj1 Mx)H3 H2(Record child rec H2 H3)Lex Here Enter)as(Child & Key).
change(YD x child)in Child;unfold YD in Active,Child.
rewrite Active in Child;injection Child as <-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind & pm & Tag & Field & _).
destruct(YeQP fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)
as(_ & _ & Frame & _).
exact(Yb8 fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
destruct(YcG x z(strlit "state_restore")args body ls rt r
(proj1 Mx)restore_quiet Enter Eval End)as(rv & ->).
assert(B:body=Yh guestFn_state_restore)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z rv Mx Base Bounds Eval Live(Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,Ya call(strlit "child")kid /\YHl(memory call)kid 168 264 /\YHl(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit & Links).
destruct(Ye2G fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)
as(Ch & _ & h & ac & sk & Access & _).
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
destruct(YcG x z(strlit "rollback_child_access")args body ls rt r
(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Eval End)as(rv & ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg & Cold & Cache).
split.
- exact(YgvT call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch H6 Access(Links child H2)Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv
Mx Ch H6 Access(Links child H2)Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral(len & room & Arg & Read & NZ & Fits).
destruct(YamQ fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
pose proof(YeLL fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R))Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
rewrite(QR5.YQ0 call ev 216 _ Mx Placed Active ltac:(cbn;auto)Empty)in Read.
injection Read as <-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.
End Qcc1.

Module Qc78.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Open Scope N_scope.
Import QS7 QgW QAo Q9y QC3 QTh QKb Qav Qay QaH Qcd Qar Qjo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QmL.
Lemma YfKJ {F}(e sn:state 64 F)rec kind pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 16=panSem.Word kind ->Yj e rec 40=panSem.Word pm ->
lreach(Yh guestFn_finish_child)e Yco sn ->
Ya sn(strlit "kind")kind /\Ya sn(strlit "msg")pm.
Proof.
intros Cur Tag Field R.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Yco<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Ya59 _ _ _ NW Rl)as ->.

change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?s _=Some ?a =>
assert(T:a=ValWord kind)by(apply(YDy s rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of Ev3 with eval ?s _=Some ?a =>
assert(T:a=ValWord pm)by(apply(YDy s rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(Yctg _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End Qc78.

Module Qc79.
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
Import QaA QgD QaFi QaHy Qab5 Qae7 Q2r QafQ QafR Q45 Q6g Qb9 Qpa Qas QY QT QU QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj Qj8 QQ Qbq QJ Qac Qag QaFK Q6i QaHE QaON Qabi Q4w QaPu QaP5 QeX Qi8 QN Qbh QgS QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QgD Qas Qep QdI QQO QuV QQ Qac QaOM Qabi Qi0 QN Qaq Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QmO Qa1n QaGD QaS QbM Qa2 Qpa.

Import QaHy Qcj Qa8l Qap Qjq QY QaJp Qbl8 QJ ProtectedGlobal QU Qah Qew.

Import QOR QaR QPb.
Lemma YfA2(s sn en z h last t:T)child err empty
bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):
mapped s ->YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yau s ->YbH bs tx log bo arr floor ->
Ybf s child msg ->
YaV3 bs pl rows n bo arr tx log buf dir msg fence first s ->
YZ s bs tx msg fence first owns ->
YeO dir(w2n arr+128) (w2n tx)owns s ->
Yl sn=Yl s ->evaluate(Yco,sn)=(None,t) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
Yj t child 160<>panSem.Word(n2w 0) /\
YeO dir(w2n arr+128) (w2n tx)owns t /\Ybf t child msg.
Proof.
intros M Fr Act Empty Links Bounds Child Start Rt Read Eq Whole Pre Run Caught Err Handler End.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(Yahl s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).
assert(Op:Yk5 s h).
{ pose proof Fee as(G & D & B & W0);exact(conj G(conj D(conj B(Y6p _ _ _ Fr Fee)))). }
destruct(Ybsy bs pl rows n bo arr tx log buf dir msg fence first s h floor M Bounds Start Op)
as(_ & addr & prior & State & Floor).
destruct(Yarn h u Mh Restore)as(e & w & Fe & W & Fl).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Yb8 h e Fe(Lh Links))as Le.
pose proof(YHZ h e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Fe State)as Live.
pose proof(YU7 e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YJ2 e w bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_ & _ & Protected & Reserve & Pass).
pose proof(Yn3 h e u(Ymc h e Fe)
(Yn3 e w u Protected(Ymc w u Fl)))as High.
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YaoG u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
split.
{ rewrite(f_equal(fun st=>Yj st child 160)End:Yj t child 160=Yj last child 160),Flag.
intro Bad;injection Bad as Eq0;exact(NZ Eq0). }
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:YLC u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }


pose proof(YgR w u bs tx msg fence first owns Fl
(Reserve owns(YgR h e bs tx msg fence first owns Fe Rh)))as Ru.
destruct(Yahl u t child bs tx msg fence first owns Fr Change Ru)as(_ & Final & _ & Transfer).
split.
2:{ apply Transfer;exact(Ym7 w u child msg(f_equal memory Fl)
(Ycqi e w bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child
Old Protected Pass Fr(Ym7 h e child msg(f_equal memory Fe) (Chh Child)))). }
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Byte & _).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _ & Tx & Fence & Msg & Fit & _) & _).
refine(YLf dir tx _ owns sn t Ms(Ym8 _ _ _ _ s sn Eq Read)_ Dom Byte _ _ _).
- intros low Ptr.
assert(He:Yo e low).
{ change(Yo(Yl e)low);rewrite Fe;change(Yo h low).
unfold Yo;rewrite Keys;change(Yo(Yl s)low);now rewrite <-Eq. }
unfold Yo in He,H;rewrite H in He;injection He as <-.
destruct(proj2(proj2(proj2 High)) (w2n hp)(ex_intro _ hp(conj(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr")) (f_equal(@globals 64 _) (eq_sym Fe)))H)(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;split;[unfold Yo;rewrite(proj1 Change);exact Stop|exact G].
- refine(Yao(strlit "bal_accounts")YgW _(Yco,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- refine(Yao(Yae false)YgW _(Yco,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- intros b len O _ Bound p Cell.
pose proof Rt as(top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sizes).
destruct(Sizes b len O)as(L & Size & _).
assert(Below:forall q,Yo e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len
Live Floor Le Bound)as Group.
exact(eq_trans(Final b len O p Cell)(eq_trans(f_equal(fun a=>memory a p)Fl)
(eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)
(eq_trans(f_equal(fun a=>memory a p)Fe)(eq_trans(First b len O p Cell)(f_equal(fun a=>memory a p)(eq_sym Eq))))))).
Qed.
End Qc79.

Module Qc8a.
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
Import QaA Qkh QaTP Qae7 QaG2 QakH Qb9 Qpa Q8N QTz QdA Qas QY QT QU QdI Qjq Qcz QZ Qap QaE QQ QJ Qac Qag QaFK QaUL Qacw Q6i QMf QauK QAv Q4w QeX QjA QaG QmP QN Qaq Qbh QgS Qnt Qad Qbo QcC Qae.
Import Qaz Qadd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.

Import Q5v QaFV.
Lemma YjOC(en mid last:T)child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
mapped en ->YD en child ->YG child ->YZw en child ->
Yau en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower YpY ->
evaluate(Qcz.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\YiV en bs tx msg fence first target) ->
Yj mid child 160=panSem.Word(n2w 0).
Proof.
intros M A Fr(fp & top & Fp & Sp & Le & Top)Links Owned Room Reg Publish Run Time Ret(target & Read & Above0 & Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp & os & fs & ws0 & H & Al & Cap & _).
destruct(YdSR en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:YWk bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.

destruct(YbLW en bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YEO en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgJ en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaN _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Low:scratchStart<=w2n(child+n2w 160)%w).
{ destruct Fr as(L & Roof & _);rewrite Yq by lia;lia. }
assert(Order:YZw x(child+n2w 160)%w).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|].
destruct Fr as(L & Roof & _);rewrite Yq by lia;lia. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)
(conj Rx(YsY en x bs tx msg fence first owns _ _ R Step Links))
_ Low Order)as(_ & Keep).
unfold Yj;rewrite(f_equal fst MG:memory mid=memory y),Keep;exact Zero.
Qed.
End Qc8a.

Module Qc8b.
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
Import QaA Qkh QaTP Qae7 QaG2 QakH Qb9 Qpa Q8N QTz QdA Qas QY QT QU QdI Qjq Qcz QZ Qap QaE QQ QJ Qac Qag QaFK QaUL Qacw Q6i QMf QauK QAv Q4w QeX QjA QaG QmP QN Qaq Qbh QgS Qnt Qad Qbo QcC Qae.
Import Qaz Qadd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.

Import Q5v QaFV.

Import Qc78 Qc79 Qc8a Qbl8 QmO Qa3 QblT Qab5 Qcj Qya.

Lemma YfDy(en sn mid last:T)child rec parent prev result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
YDX en child rec parent prev ->
Yag2 en bs tx msg fence first ->YZw en child ->
YbH bs tx log bo arr floor ->
Yau en ->Ybf en child msg ->
YaV3 bs pl rows n bo arr tx log buf dir msg fence first en ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YeO dir(w2n arr+128) (w2n tx)owns en ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower YpY ->
evaluate(Qcz.finish_body,en)=(result,last) ->lower<=clock last ->
lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Yj sn child 160=panSem.Word(n2w 0) ->Ya sn(strlit "child")child ->
evaluate(Yco,sn)=(None,mid) ->Yj mid child 160<>panSem.Word(n2w 0) ->
YeO dir(w2n arr+128) (w2n tx)owns mid /\Ybf mid child msg.
Proof.
intros Facts(ev & slot & p & Ev & Slot & _ & _ & _ & kind & pm & Tag & Field & Target)
Order Bounds Links Child Seed Owned Room Reg Read Publish Body Cut Lex Eq K Zero Ch Run Fail.
destruct Facts as(_ & _ & _ & empty & _ & _ & _ & _ & _ & M & A & Cur & _ & _ & Fr &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _).
unfold YD in Ev;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Slot;injection Slot as <-.
destruct(YfKJ en sn rec kind pm Cur Tag Field Lex)as(Kind & Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as <-.
destruct(YaqP _ _ _ _ _ _(Yac _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)
as(d & done & Site & C & N & Same & [(rv & Exec & End)|(err & h & final & Exec & _ & Err & H & Handler & End)]).
- exfalso;apply Fail.
assert(Z:Yj en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yj a child 160)(eq_sym Eq))Zero)).
refine(YjOC en mid last child pm result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Body Cut _(Target eq_refl Z)).
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exact(proj2(YfA2 en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed(proj1 Reg)Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)).
Qed.
End Qc8b.

Module QcM2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qig QcH QJf Qavd Qug Qbt5 Qto QY Qah QR6 QeJ QcK QaK QaxW Qf7 QaE QbQ QdL QQ QbS Qbp Qab QJ Qac Q6C QN Qaq QG Qad Qaw.
Import QvN Qh0 QGm QgK Qi0 QjB QoU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.



Import ListNotations.

Import QDP Qf3 QeX.

 
Definition YbYQ {F}(s:state 64 F) (bs a:word 64):=
w2n a+8<=w2n bs \/
exists world item b len,YaA s world item /\YnD world item b len /\YA b len a.

Lemma Yj0Y {F}(s:state 64 F)bs tx msg fence first frames parent previous ws item hp:
Yo s hp ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
YaA s ws item ->Yb7 s ws bs ->YsB bs tx msg item ->
Ycn s bs tx msg fence first frames ->List.In(parent,previous)frames ->
Yjs s bs tx msg fence first parent ->YYf msg s frames ->
(forall a,YbYQ s bs a ->w2n a+8<=w2n hp) /\
(forall base size,YcJ s parent base size ->
forall a,YbYQ s bs a ->w2n a+8<=w2n base \/w2n base+size<=w2n a).
Proof.
intros Hp Bs End Live Placed Loc(owns & Reg & Held)In Log Gap.
pose proof(proj2(YkR s ws bs item Live Placed))as Floor.
split.
- intros a[Early|(w & q & b & len & L & R & W)];[lia|].
destruct L as(h & H & _ & _ & Ws & C).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Ykw s hp w q Ws C b len R)))as Fit.
unfold YA in W;lia.
- intros base size Alloc a A.
assert(Above:w2n msg+176<=w2n base).
{ destruct Alloc as[Seg|(l & cap & Slot & D & K & Sm & Low & _)].
- exact(proj2(Held parent previous In base size Seg)).
- exact(proj1(Log l base cap Slot D K Sm Low)). }
destruct A as[Early|(w & q & b & len & L & R & W)];[lia|].
destruct(live_cache_unique s ws item w q Live L)as[-> ->].
unfold YA in W;destruct R as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b len Seg)))as[High|Before];[|lia].
specialize(Gap ws item Live parent previous In base size Alloc b len Seg High).
unfold YS in Gap;lia.
Qed.
End QcM2.

Module Qc8c.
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

Import QaA QgD Qb9 Qas QbF QdX QlB QP7 Qh5 QaG Qaz QaO.
Import QcM2 Qi0 Qno QoU QP2.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Lemma Ygv2(u z:state 64 F)child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->YG parent ->w2n child+280<=w2n parent ->
Ya u(strlit "child")child ->Ya en(strlit "child")child ->
YD u parent ->Ybd u ->Yee u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yb0O bs tx msg fence first u parent ->
(forall previous,YYf msg u[(parent,previous)]) ->
YmE en bs pl rows n bo arr tx log buf msg fence first ->
YFq en bs tx msg fence first hp old fresh warm owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Yc0 u(Yh guestFn_incorporate_child_on_success)en ->
evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,YaiM bs tx msg((old++fresh)++warm)parent fence watch \/YbYQ en bs watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles(previous & rest & Pl & Cur & Pk & C & Logs)Clear(world & item & Loc & Placed & Live & _)Rows Cover Visit Run.
assert(Stack:Ya0 u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:Yd0 u parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Stack Handles).
assert(L:YUE u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr & Al & Max & _).
refine(Yqk en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
_ Ptr Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
destruct Rows as(H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold Yf5;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(Yad8 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia)Logs)as(Own & Floor).
pose proof Layout as(_ & _ & _ & BsEnd & _).
assert(Single:Ycn u bs tx msg fence first[(parent,previous)]).
{ destruct C as(other & Tabs & Frames);exists other;split;[exact Tabs|].
intros p r[Eq|[]];apply(Frames p r);left;exact Eq. }
destruct(Yj0Y u bs tx msg fence first[(parent,previous)]parent previous world item hp Ptr
ltac:(lia)ltac:(lia)Live Placed Loc Single(or_introl eq_refl)Logs(Clear previous))as(Fit & ApartPacket).
set(R:=fun a=>YaiM bs tx msg((old++fresh)++warm)parent fence a \/YbYQ en bs a).
assert(Sites:Yiy u parent R /\Yuh u R).
{ refine(Yb7f u child parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
((parent,previous)::rest)C(or_introl eq_refl)Pk M Fr Gap Ch I Own Floor hp old fresh warm L
(YbYQ en bs)R(fun a A=>A)Fit _ _).
- intros l d cap Slot D K Sm H;apply ApartPacket;right;exists l,cap;auto 8.
- intros b len Seg;apply ApartPacket;now left. }
destruct Sites as(Log & Union).
assert(Entry:Yiy en parent R).
{ destruct Log as(l & data & count & cap & Slot & Vec & Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(YbRa u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|A];[|left;lia|left;exact(Fit a A)].
exact(YbvM u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr a B). }
assert(Away:forall a,R a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Early]|A].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: try pose proof(Fit a A).
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply Ypy;[exact Fr|cbn in J;intuition lia|lia]|
apply Ypy;[exact Fr|lia|lia]]. }

exact(YdbL u en z parent child hp rv R M Visit Fr Gap(proj1(proj1 I)) (proj1(proj1 I))Ch'
Ptr Limit Band(or_introl(or_introl(or_intror eq_refl)))Away Entry Union Run).
Qed.


End Body.
End Qc8c.

Module Qa95.
Import Qbb QaG.
Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QRV QbW Qbm Qcb Qbx Qa4 Q7X.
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
Import QaA QgD Qas QY QT Qdd QdI QbOc Qa4d Qbr0 Qc5 QbC Qj7 Qan QZ Qap Qbxj QbKF Qko Qak Qbg QaE Qaj QaD QbK QaV QQ QeV Qmc Qab Qai Qbq Qdp Qbn Qd7 QdW Q3B Qaf Qao QJ QbPv Qac QAv Qb5i QbPX QW1 QcU Qic Qarc QhK Q7X QbYY QXv Qaa QN Qaq QG Qad Qbo QkD Qam QatN QdZ QcC.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import QrF QaHG Qno QpP Q83 QlV QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import Q7X QamX QCc QaTT.


Import QdL QOr Qax7 Qh5 QF6 Qad.

Definition Ya50(s t:S)bs tx msg(owns:word 64->N->Prop):= (forall h old fresh warm,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s h owns((old++fresh)++warm) ->forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).

Lemma Yh6M(s t:S)bs tx msg fence first owns h top:
YZ s bs tx msg fence first owns ->
Yo s h ->Yo t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
Ya50 s t bs tx msg owns ->
commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Ptr Top Span D B Ts Keep Read(Storage & bound & Hb & Seed).
destruct(YyX s bs tx msg fence first h owns R Ptr)as(os & fs & ws & Bl & Tx & Warm & Gr & _).
pose proof(Read h os fs ws Ptr Bl Tx Warm Gr)as Rows.
pose proof R as(h0 & _ & _ & _ & H & _ & _ & Bt & Tf & _).
unfold Yo in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
{ refine(YDb s t tx fence Storage D Ts _);intros;apply Keep;lia. }
exists top;split;[exact Top|refine(Yaox t tx h top _ Span)].
apply(YVK s t tx h Seed D B).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt h);pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(Ya6 s h h q r Rq(YaO s h r Ready)).
change(Yj s tx 16=Word(Yv q))in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg(conj Lo Hi))).
Qed.

Theorem YbRR(s t:S)bs tx msg fence first addresses h top frame(reg:word 64->N->Prop):
YZ s bs tx msg fence first reg ->
Yo s h ->Yo t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
Ya50 s t bs tx msg reg ->Yj t frame 112=Yj s frame 112 ->
transfer_fields s msg tx fence frame addresses ->transfer_fields t msg tx fence frame addresses.
Proof.
intros R H T Span D B Ts Low Read Link(C & Slot & Src & Dst).
split;[exact(Yh6M s t bs tx msg fence first reg h top R H T Span D B Ts Low Read C)|].
split;[now rewrite Link|].
destruct(YyX s bs tx msg fence first h reg R H)as(os & fs & ws & Bl & Tx & Warm & Gr & _).
pose proof(Read h os fs ws H Bl Tx Warm Gr)as Rows.
pose proof R as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
assert(Word:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros i Hi;unfold Yj;apply Rows;right;right;left;unfold YA.
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
rewrite(Word 16 ltac:(lia)),(Word 32 ltac:(lia));auto.
Qed.
End Qa95.

Module QdIY.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.
Import Qbb4.
Import QcM2.
Lemma success_cache_kept(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet
:
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,YbYQ s bs a ->memory t a=memory s a) ->
Yb1 s t bs tx msg fence first ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof(Yc7 s hp h H Ptr)as ->.
assert(New:YaA t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low
(Yh4 s t hp top world item Old(proj1 Grow)W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:Yb7 t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QdIY.

Module QdIZ.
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
Import Qc8c QdIY Qi0 Qno Qtf Qig QbM.
Import Qbrl QbSO Qb2Y Qbb4 Q9S QcU QaG Qar Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa3 QU Qc5 QY Qap Qae QaL Qad QT.
Open Scope N_scope.
Import Qbb4 QaxV QbP Qkr QaE Qm5 Qah Q5U.
Import Qb9F QbaU QP2 QKb QZ Qax Q9T.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yccb).
Local Example YaFT:arena_check YcCY success=true /\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)YcWV=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qbp7 Qa90 QmO Qaa Qae QaaV Qya QmL QbK Qgf QakC Qh5.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma ordinary_success(start en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:
YDX en child rec parent prev ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
lreach(Yh guestFn_finish_child)en site x ->YJ site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau call ->
YeO dir(w2n arr+128) (w2n tx)owns call ->
forall ev,YD x ev ->
(YG ev ->Yb0O bs tx msg fence first x ev) ->
(forall previous,YYf msg x[(ev,previous)]) ->
YmE call bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start call bs arr tx msg fence first packet ->
Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
YmE z bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
destruct Facts as(_ & _ & _ & ew & _ & _ & _ & _ & _ & M & Ev & Cur & _ & Slot & _ & Placed & Low & High & _ & _ & _ & _ & _ & _ & _ & Emp & _).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
assert(Empty:Ybd x)by exact(Yqg _ _ _ _ _(Yac _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child /\YD x parent /\site=Yc0).
{ destruct(YaHe en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(YaNT en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YRP en ds P);exact Ev.
- split;[unfold Ya;rewrite(YRP en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch & Actual & ->).
unfold YD in Actual,Active;rewrite Actual in Active;injection Active as <-.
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
destruct(Y9X success call z hp _(proj1 YaFT)Mx H Al Lim Body Logic.I)as(top & Stop & Align & Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(Ygv2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 YaFT)key Inc)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qah.Yao key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(Yfb1 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L(proj1 R) (proj2 R)Reads Stop Align Grow Keys Dom Byte(fun a A=>Keep a(or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet
H Stop Align Grow Dom Byte(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))_
(fun a A=>Keep a(or_intror A))_ Cold Exit).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (success,call) (proj1 Mx)eq_refl _ _ Body).
+ refine(YXT call z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp top old fresh warm _
Stop Align Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte _).
* destruct L as(Ptr & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold Yf5;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
* intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.
End QdIZ.

Module Qc8d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOn QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS QwA Qm5 QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Import QS7 QaY QwM QmL Qac.


Import QadF QRb Q1S Qyl Qqk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ygov {F}(e u:state 64 F)q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
Yj u child 160=panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Ybd7 e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(YRP e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
lazymatch type of ATest with eval ?y _=_ =>
assert(K:Ya y(strlit "child")child)by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(Ykx 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(Ykx 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(Ym5 _ _ _ _(QU.Ybc y _ _(n2w 160)K)E)as W
end.
injection ATest as <-;cbn[word_cmp]in Failed.
destruct(bool_decide(err=n2w 0))eqn:Z.
+ apply bool_decide_spec in Z;subst err;exact W.
+ vm_compute in Failed;discriminate.
Qed.
End Qc8d.

Module Qc8e.
Import Qao.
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
Import QgD Qas Qep QdI QQO QuV QQ Qac QaOM Qabi Qi0 QN Qaq Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QmO QaJp QbM Qab Qaa Qa3 QQv Qcz Qjq Qabj QacM Qbg QHg.
Import QccE Qeu QY Qcd Qng Qg6.
Import Qc8d.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (YeO dir lo(w2n tx)owns).


Lemma YheW(s t:state 64 F):
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Yau s ->Yau t.
Proof.
intros M X Byte Mem Keys Links bs0 tx0 B T.
pose proof(eq_trans(proj2 X)(eq_sym(proj2 M)))as Dom.
rewrite Keys in B,T by discriminate.
destruct(Links bs0 tx0 B T)as(Fl & Fields & hp & r & H & (D & Cell) & R & W).
split;[apply(Yhg s t tx0 Fl);intros;unfold Yj;now rewrite Mem|split].
- intros spec I;destruct(Fields spec I)as(h & q & P & G & Ready).
exists h,q;split;[unfold Yo;rewrite Keys by discriminate;exact P|].
split;[unfold Yj;now rewrite Mem|exact(Yhs s t h q Mem Dom Byte Ready)].
- exists hp,r;split;[unfold Yo;rewrite Keys by discriminate;exact H|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(Yhs s t hp r Mem Dom Byte R)W)].
Qed.

Lemma Yhej(en x:state 64 F)site args:
mapped en ->covered en ->Yau en ->
lreach Qcz.finish_body en site x ->YJ site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Yco,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->
Yau mid /\covered mid) ->
Yau x /\covered x.
Proof.
intros M C Links At Here Pre.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
destruct(YaHe en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(Ygov en x site args kid A At Here Arm). }
destruct(YaNT en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
unfold Yj in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
destruct(Pre sn mid Lex E Ch Run Mem Clean)as(L & Cov).
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
pose proof(YP _ _ _ _ Run S)as Y.
assert(B:be(set_var(strlit "empty")v ds)=be mid).
{ rewrite Byte,(QHg.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)). }
exact(conj(YheW mid(set_var(strlit "empty")v ds)Y X B Mem Keys L)(YbpQ dir tx lo owns mid(set_var(strlit "empty")v ds)Y X B Mem Keys Cov)).
- exact(conj(YheW en ds M X Byte Mem Keys Links)(YbpQ dir tx lo owns en ds M X Byte Mem Keys C)).
Qed.
End Switch.
End Qc8e.

Module Qc8f.
Import Qao.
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
Import QgD Qas Qep QdI QQO QuV QQ Qac QaOM Qabi Qi0 QN Qaq Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QmO QaJp QbM Qab Qaa Qa3 QQv Qcz Qjq Qabj QacM Qbg QHg.
Import QccE Qeu QY Qcd Qng Qg6.
Import QcH QjA QoU.
Import ListNotations.
Lemma switch_gap {F}(s t:state 64 F)msg frames:
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YYf msg s frames ->YYf msg t frames.
Proof.
intros M X Byte Mem Keys Gap w item Live p q In b len Alloc.
assert(Old:YaA s w item).
{ destruct Live as(h & H & A & Cap & Low & Ready).
exists h;split;[unfold Yo;rewrite <-Keys by discriminate;exact H|].
refine(conj A(conj Cap(conj Low(Yh4 t s h h w item Ready(N.le_refl _)_
(eq_trans(proj2 M)(eq_sym(proj2 X))) (eq_sym Byte)_)))).
- symmetry;apply Keys;discriminate.
- intros;now rewrite Mem. }
refine(Gap w item Old p q In b len _).
unfold YcJ,Yef,Yj in *;now rewrite Mem in Alloc.
Qed.

Import Qc8d.
Lemma Yhef {F}(en x:state 64 F)site args rec parent msg:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
Yj en rec 0=panSem.Word parent ->(forall prev,YYf msg en[(parent,prev)]) ->
lreach Qcz.finish_body en site x ->YJ site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Yco,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->
forall prev,YYf msg mid[(parent,prev)]) ->
forall e,FLOOKUP(globals x)(strlit "ev")=Some(ValWord e) ->forall prev,YYf msg x[(e,prev)].
Proof.
intros M Cur Slot Old At Here Pre e Active prev.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
destruct(YaHe en x site args At Here)as[Arm|(ds & _ & Mem & Switch & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(Ygov en x site args kid A At Here Arm). }
destruct(YaNT en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & Switch & Keys & -> & _).
change(FLOOKUP(globals ds)(strlit "ev")=Some(ValWord e))in Active.
rewrite(Switch rec parent Cur Slot)in Active;injection Active as <-.
unfold Yj in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
refine(switch_gap mid _ msg _(YP _ _ _ _ Run S)X _ Mem Keys(Pre sn mid Lex E Ch Run Mem Clean prev)).
rewrite Byte,(QHg.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)).
- rewrite(Switch rec parent Cur Slot)in Active;injection Active as <-.
exact(switch_gap en ds msg _ M X Byte Mem Keys(Old prev)).
Qed.
End Qc8f.

Module Qc8g.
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
Import QaA Qkh QaTP Qae7 QaG2 QakH Qb9 Qpa Q8N QTz QdA Qas QY QT QU QdI Qjq Qcz QZ Qap QaE QQ QJ Qac Qag QaFK QaUL Qacw Q6i QMf QauK QAv Q4w QeX QjA QaG QmP QN Qaq Qbh QgS Qnt Qad Qbo QcC Qae.
Import Qaz Qadd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.

Import Q5v QaFV.

Import Qc78 Qc79 Qc8a Qbl8 QmO Qa3 QblT Qab5 Qcj Qya.

Import QcMZ Qae7.

Lemma Yhel(en sn mid:T)child rec parent prev
bs pl rows n bo arr tx log buf dir floor msg fence first(owns:word 64->N->Prop):
YDX en child rec parent prev ->
Yag2 en bs tx msg fence first ->
YbH bs tx log bo arr floor ->
Yau en ->Ybf en child msg ->
YaV3 bs pl rows n bo arr tx log buf dir msg fence first en ->
YZ en bs tx msg fence first owns ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
YeO dir(w2n arr+128) (w2n tx)owns en ->
lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->
evaluate(Yco,sn)=(None,mid) ->Yj mid child 160=panSem.Word(n2w 0) ->
exists message,returned_deposit en en mid child message /\
(exists target,Yj en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\YiV en bs tx msg fence first target).
Proof.
intros Facts(ev & slot & p & Ev & Slot & _ & _ & _ & kind & pm & Tag & Field & Target)
Bounds Links Child Seed Tables Sizes Read Lex Eq K Ch Run Clean.
destruct Facts as(_ & _ & _ & empty & _ & _ & _ & _ & _ & M & A & Cur & _ & _ & Fr &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _).
unfold YD in Ev;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Slot;injection Slot as <-.
destruct(YfKJ en sn rec kind pm Cur Tag Field Lex)as(Kind & Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as <-.
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
2:{ exfalso;exact(proj1(YesF en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Read Eq K Ch Dirty Run)Clean). }
destruct(YaqP _ _ _ _ _ _(Yac _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)
as(d & done & Site & C & N & Same & [(rv & Exec & End)|(err & h & final & Exec & _ & Err & H & Handler & End)]).
- assert(Z:Yj en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yj a child 160)(eq_sym Eq))Zero)).
exists pm;split;[|exact(Target eq_refl Z)].
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exfalso;exact(proj1(YfA2 en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed Tables Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)Clean).
Qed.
End Qc8g.

Module QbPY.
Import QaaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgD Qas QT QU QdI QbC Qiu QQ Qab QaPd Qdp QJ QaW QaNC QAv QY7 QaKj QcU Qic Qaa QN Qaq Qbo QaT QcC.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate Yi guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\Yau s).

Lemma YcZY:
mapped entry ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
YbH bs tx log bo arr floor ->Ybt entry log ->
YTp root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n watch+8<=w2n bs ->YA b l watch ->
YV1 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
YbH2 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key & Address & OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yag owns hash top).
set(reg:=fun st:state 64 F=>Ybr st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\Yau x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yb6p site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R & W) & Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y E W).
- intros x((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys((R & W) & Prev);split.
2:{ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+ refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(YsY x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R & Prev) & Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y8E hash top hash 32 Al(Ymq _ _) (N.le_refl _)Fit a W). }
pose proof(YlK root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YaQa x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y2W tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y2W;cbn[List.In];tauto)
ltac:(unfold Y2W;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(BL & _);lia].
- intros body x out v Kind Visit K(R & Word0)Run;pose proof(YaN _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New & Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End QbPY.

Module QdI0.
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
Import QaA Qf8 QgD Qht Qas QY QT QP5 QdI QbC Qdl QZ QQ QVN Qab QaW Qac QAv Q0U Qub Q1a QcU Q0G Qic QVH Qaq Qaz QaO Qad Qbo QaT QAy QcC.
Import Qbpt Qbwv QaR Qh5 Qae.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YjUF {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbH bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size /\YA region size watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->(reg t /\Yau t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J & Cap)Geo Buf End watch Below(region & size & Held & Piece)Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qf8.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).

set(P:=fun s:state 64 F=>reg s /\Yau s /\Yj s tx 32=Yj en tx 32 /\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0 & B0 & _ & C0);exact(conj(conj A0 B0)C0)).
refine(YbKI en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R & W & Cell & Kept);split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Yb8 s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R & W & Cell & Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;auto].
- intros b u v value Kind At Eval(R & W & Cell & Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Ypw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd4 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+ destruct(Ycyv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(Yc1A en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ now rewrite(Cells region size watch Held Piece). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjn u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yb8x u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
* split.
{ pose proof(proj1 R)as(hp & o & f & w & H & _).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMx u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|left;lia]].
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+ destruct(YVF en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Ycvt u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt & L & Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ rewrite(Cells region size watch Held Piece);[exact Kept|lia]. }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia|lia].
Qed.
End QdI0.

Module QdI1.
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
Import QaA QgD Qas QT QDp QCT QU QdI QbC QQ Qab Qdp QJ QaW QAv QY7 QcU Qic QWd QIr Qad Qbo QaT QAy QcC.
Import Qaq Qac.
Import Qbpt Qbwv QaR Qh5 Qae.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YjUG {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbH bs tx log bo arr floor ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size /\YA region size watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yau u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v /\Yau v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->(reg t /\Yau t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J & Cap)Geo watch Below(region & size & Held & Piece)Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s /\Yau s) /\memory s watch=memory en watch).
refine(Y1w en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R & W) & Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 s z E W).
- intros s z Ms Data Dom Byte((R & W) & Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R & W) & Kept).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Ypw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd4 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(YyG en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(Yx3 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YaQa u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YVG tab key val value
(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YVG;cbn[List.In];tauto)
ltac:(unfold YVG;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(Above & _);lia].
+ destruct(Clear u v value At R W Eval ltac:(lia))as(New & Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End QdI1.

Module Qcc2.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QU Q8O QafO QbC Qan Qaj QQ Qab Qai Qdp Qaf QJ Qu5 QY4 QcU QavA Qaa QN Qaq QG QakR QdZ QfN QfW.
Import Qbo Qad Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem YgvP(Choice:YTd deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
(forall a,watch a ->w2n YF<=w2n a /\Ya9 start a) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Y5g deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+ exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Bounds a W)as(L & Order).
destruct(YYS input ctxt s0 k _ en child x a D Origin At Order)as(nib2 & Key2 & Gap2).
rewrite Bound in Key2;injection Key2 as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
* apply(YjH x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
* apply(YC4 x z a v C);[|exact Ev].
apply(YDn input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets & Wit).
enough(Both: Q mid /\Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yabl en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QavA.pre_getter_checked])
Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R)a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R)a W)(Prev a W)).
- split.
+ intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+ intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcc2.

Module QbPZ.
Import QdI0 QdI1 Qcc2.
Import Qu5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgD Qas QT QU QdI QbC Qiu Qan Qaj QQ QcQ Qab Qai QaPd Qdp QJ QaW QUl QVf Qa7t QAv QY7 QaKj QcU Qic QaH5 QhK QavA Qaa QIP QG Qad QaT QdZ QcC Qae.
Import QCM Q1n Q1b Qaz.
Import Qm8.
Open Scope N_scope.

Import alignment.
Import QZ QY.

Import QccC Qcl0 QaaF QcwP Qaq QN.
Local Opaque evaluate Yi guestAst.

Theorem YcZX input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->Ybt entry log ->
YTp root ->Ygo start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall region size watch,owns region size ->YA region size watch ->
w2n watch+8<=w2n bs ->w2n YF<=w2n watch ->Ya9 start watch ->
YV1 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low Early Order.
intros wide More body x out v key Kind Get Name Query(R & Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(YlK root entry _ x log(proj1 M)Stable To J)as Names.
refine(YjUG x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(YoV input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(YlK root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(YjUF u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygo start(Yh guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YaP8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(Y8t _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & TF & FM & _).
destruct(YgvP _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)
D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))
ltac:(intros q ->;exact(conj Early Order))ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_ & Keep).
exact(Keep watch eq_refl).
Qed.
End QbPZ.

Module QbHS.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QME QcH QlV Qno Qtf Qos Qh0 QN9 Q3v QcX.
Import Parameters.


Import Qa95 Qax7 Qb9 Qh5.
Import Qbb4.

Import Qbx Qcn.
 
Lemma cache_after_reserved_writes(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet:
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yb1 s t bs tx msg fence first ->
(forall more,YZ s bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->YA b l watch ->
memory t watch=memory s watch) ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
Yba start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory t a=memory s a) ->
YmE s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
YmE t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof Old as(Name & (_ & Slot) & _ & Fit & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:Yb7 t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Fit).
intros;apply Below;lia. }
assert(New:YaA t world item).
{ destruct(Frame _ Group)as(top & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(YcT(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds(array_order(table_arrays_at item)) ((YcT(table_arrays_at item)+1)*8)_))).
right;right;right;right;right;auto. }
assert(R:YbR s top world item).
{ destruct Old as(Nm & Slot0 & Size & Older & Base & Width & Wide & Half & Ak & An & Ao & _ & Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low
(Yh4 s t top top world item R(N.le_refl _)W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold YA in C;lia.
- destruct(Gap b len Seg)as[Early|Late].
+ pose proof(Yc1 s h item b len Ready Seg).
apply Below;unfold YA in C;lia.
+ exact(Upper _ Group b len a(or_intror(or_intror Seg))Late C). }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QbHS.

Module Qbsl.
Import QbPY QbPZ QaFX Qig.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import QbHS Qa8L QrF QagA Qig Qcn Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Q5v Qcz Qcn QcC.
Definition YaIS(start:state 64 HostMemory.HostMemory) (bs:word 64) (x y:state 64 HostMemory.HostMemory):=
Yau y /\
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
(forall world,Yba start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory y a=memory x a).

Theorem Yct5 input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->Ybt en log ->

Ygo start Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->w2n msg+176<=w2n packet ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected en lower
(YaIS start bs).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(Reg & Links).
assert(J:YTp Qcz.finish_body)by(split;reflexivity).
pose proof(YGG input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(_ & New).
split;[exact New|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
split;[exact(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)|].
intros world(Front & _ & _ & nib & K & Bound)a Lo Hi.
assert(Order:Ya9 start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(Yp6 x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YA(n2w 88)(w2n bs+80-88)a).
{ unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(Yb0L _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start a M(Yad _ _ _ D)Root Prefix
(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
(ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_
x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(YcZY _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(YcZX input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.
End Qbsl.

Module Qc8h.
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
Import QaA Qkh QaTP Qae7 QaG2 QakH Qb9 Qpa Q8N QTz QdA Qas QY QT QU QdI Qjq Qcz QZ Qap QaE QQ QJ Qac Qag QaFK QaUL Qacw Q6i QMf QauK QAv Q4w QeX QjA QaG QmP QN Qaq Qbh QgS Qnt Qad Qbo QcC Qae.
Import Qaz Qadd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.

Import Q5v QaFV.
Import Qbsl Qcn Qadd.
Lemma YgsC(start en mid last:T)child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
mapped en ->YD en child ->YG child ->YZw en child ->
Yau en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower YpY ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(YaIS start bs) ->
evaluate(Qcz.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\YiV en bs tx msg fence first target) ->
Yau mid /\
(forall world,Yba start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a) /\
(forall b len,owns b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->
forall a,YA b len a ->memory mid a=memory en a) /\
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a).
Proof.
intros M A Fr(fp & top & Fp & Sp & Le & Top)Links Owned Room Reg Publish Upper LowKeep Run Time Ret(target & Read & Above0 & Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp & os & fs & ws0 & H & Al & Cap & _).
destruct(YdSR en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:YWk bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.

destruct(YbLW en bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YEO en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgJ en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaN _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
pose proof(YsY en x bs tx msg fence first owns _ _ R Step Links)as Lx.
destruct(LowKeep x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(Ly & _ & Low).
destruct(Upper x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(_ & Above).
pose proof R as(h0 & _ & _ & _ & H0 & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
split;[exact(YGe y mid MG D B Ly)|].
split.
- intros world Space a Lo Hi;rewrite(f_equal fst MG:memory mid=memory y), (Low world Space a Lo Hi).
exact(table_older_words _ _ _ _ Step a ltac:(lia)).
- split.
+ intros b k O Early End a Fit;rewrite(f_equal fst MG:memory mid=memory y), (Above owns(proj1 Rx)b k a O Early Fit).
unfold YA in Fit;exact(table_older_words _ _ _ _ Step a ltac:(lia)).
+ intros a AboveChild.
pose proof(proj1 Fr)as Base.
assert(Order:YZw x a).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|lia]. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx)a ltac:(lia)Order)as(_ & Keep).
rewrite(f_equal fst MG:memory mid=memory y),Keep.
apply W;[lia|].
intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia.
Qed.
End Qc8h.

Module QdI2.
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
Import QaA Qkh QaTP Qae7 QaG2 QakH Qb9 Qpa Q8N QTz QdA Qas QY QT QU QdI Qjq Qcz QZ Qap QaE QQ QJ Qac Qag QaFK QaUL Qacw Q6i QMf QauK QAv Q4w QeX QjA QaG QmP QN Qaq Qbh QgS Qnt Qad Qbo QcC Qae.
Import Qaz Qadd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.

Import Q5v QaFV.
Import Qbsl Qcn Qadd.
Import Qc8h QaeU QmO QaJp QaIu QcH Qtf Qi0 Qh0 Qig QbM ProtectedGlobal Qah Qjq Qew.
Lemma returned_merge_inputs(start en sn mid last:T)parent child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
mapped en ->YD en child ->YG child ->YZw en child ->
Yau en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower YpY ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(YaIS start bs) ->
evaluate(Qcz.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\YiV en bs tx msg fence first target) ->
Yl sn=Yl en ->evaluate(Yco,sn)=(None,mid) ->
process_cache_exit start en bs arr tx msg fence first packet ->
YeO dir(w2n arr+128) (w2n tx)owns en ->
(forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,YaA t w q ->YaA en w q) ->
forall previous,YYf msg t[(parent,previous)]) ->
(forall previous,YYf msg mid[(parent,previous)]) /\
Yau mid /\YeO dir(w2n arr+128) (w2n tx)owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(YgsC start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller & Below & Band & High).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal(@globals _ _)Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w & item & region & bytes & _ & _ & _ & _ & Space & Place & Cache & _).
pose proof Cache as(_ & _ & _ & _ & _ & Key & (_ & Slot) & _ & RoomW & _).
pose proof Curr as(_ & _ & _ & _ & _ & Key0 & _).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yco,sn)(proj1 Ms)eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as <-.
assert(Same:item=row).
{ apply(YaGD en mid w item row Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & EqTab & Limit & _).
unfold Yj in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
Yj mid b i=Yj en b i).
{ intros b i L U;unfold Yj;apply(Below w Space);
rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(YaAM en sn mid M Eq Exec)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_ & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)owns en mid M Read _ Dom(eq_trans Byte(f_equal(@be _ _)Eq))_ _ Band).
+ intros h H;destruct(proj1 Reg)as(h0 & _ & _ & _ & P & _ & Max & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Ptr & G & _).
exists top;auto.
+ rewrite <-Gl;refine(Yao(strlit "bal_accounts")YgW _(Yco,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
+ rewrite <-Gl;refine(Yao(Yae false)YgW _(Yco,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
Qed.
End QdI2.

Module QdI3.
Import QcMZ Q44 Qbl8.
Import QmO QccE QcMu QacM Qbg QHg.
Import Qcc1.
Import QgD QcC.
Import QsI.
Import Qa8L QblT.
Import Qak6 QG7 Qam.
Import Qazt QdI Qas QaA QbC.
Import Qc77 Qcw5 QccD Qcj QlT Qgp Qc5.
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
Import QcM1 QcM0 QrF QR5.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc8b Q5v.
Import QdIZ Qbp7 Qi0 Qas QaA Qaz.
Import Qc8e.
Import QaaV.
Import Qc8f.
Import Qc8g Qae7 QblT Qnt.
Import QdI2 Qbsl Qtf QcH.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_rows_at_entry en child rec parent prev result last:
evaluate(Qcz.finish_body,en)=(result,last) ->lower+1<=clock last ->
YeO dir(w2n arr+128) (w2n tx)owns en ->
YbH bs tx log bo arr floor ->
YaV3 bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
YDX en child rec parent prev ->
Yag2 en bs tx msg fence first ->YZw en child ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower YpY ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
Yau en ->
Ybf en child msg ->
Yanm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower ->
(forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,YaA t w q ->YaA en w q) ->
forall previous,YYf msg t[(parent,previous)]) ->
process_cache_exit start en bs arr tx msg fence first packet ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(YaIS start bs) ->
(forall site x args ls,lreach Qcz.finish_body en site x ->YJ site(strlit "state_restore")args ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first(set_locals ls(dec_clock x))) ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay
site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & _).
pose proof(Yac _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:YeO dir(w2n arr+128) (w2n tx)owns x /\Ybf x child msg).
{ destruct(YbrE en x site args Lex Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
2:{ exact(conj(YbpQ dir tx _ owns en ds M X Byte Mem Keys Covered)
(Ym7 en ds child msg Mem Child)). }
pose proof(Ye2B en x site args child Active Lex Here Arm)as Fail.
destruct(YbY5 en x site args Lex Here Arm)as(sn & mid & ds & v & At & Eq & Ch & Run & _ & Mem & _ & Keys & -> & _).
assert(Failed:Yj mid child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite <-Mem;exact Fail. }
assert(After:YeO dir(w2n arr+128) (w2n tx)owns mid /\Ybf mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(Yc9S sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q44.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(Ym8 _ _ _ _ en sn Eq Covered)
(Ym7 en sn child msg(f_equal memory Eq)Child)). }
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(YfDy en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia)At Eq K Zero(eq_trans Ch Active)Run Failed).
- pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
exact(proj2(YesF en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Covered Eq K(eq_trans Ch Active)Dirty Run)). }
destruct After as(C & L).
split;[|exact(Ym7 mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
refine(YbpQ dir tx _ owns mid _(YP _ _ _ _ Run Sn)X _ Mem Keys C).
rewrite Byte,(QHg.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym Eq)). }
split;[exact(Ym8 _ _ _ _ x call eq_refl(proj1 Site))|].
intros kid A;unfold YD in A;rewrite Active in A;injection A as <-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en(fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & Cur & _ & ReadParent & _).
assert(Prefix:forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Yco,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->
(forall previous,YYf msg mid[(parent,previous)]) /\
Yau mid /\YeO dir(w2n arr+128) (w2n tx)owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(Yc9S sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q44.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(Yb8 en sn Eq Links)(Ym8 _ _ _ _ en sn Eq Covered))].
intro prev0;change(YYf msg(Yl sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(Yhel en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns
Facts Frames Bounds Links Child Seed(proj1 Reg)Sizes Covered Path Eq K(eq_trans Ch Active)Run(Clean child Active))
as(message & Ret & Target).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia)Ret Target Eq Run Exit Covered Through). }
pose proof(Yhef en x site args rec parent msg M Cur ReadParent EntryGap Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl))e Act)as Gap.
destruct(Yhej dir tx(w2n arr+128)owns en x site args M Covered Links Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller & Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns
start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End
(conj(proj1 Live)(Yb8 x call eq_refl Caller)) (Ym8 _ _ _ _ x call eq_refl Reads)e Act(fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut
(conj(proj1 Live)(Yb8 x call eq_refl Caller))e Act Fr Pop)
Gap(proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev & slot & p & Ev & Slot & _ & _ & _ & Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold YD in A,Ev;rewrite Ev in A;injection A as <-.
rewrite Slot in K;injection K as <-;exact Record.
Qed.
End Driver.
End QdI3.
