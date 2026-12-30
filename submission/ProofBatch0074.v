From Candidate Require Import ProofBatch0068 ProofBatch0043 ProofBatch0013 ProofBatch0004 ProofBatch0047 ProofBatch0030 ProofBatch0042 ProofBatch0000 ProofBatch0014 ProofBatch0015 ProofBatch0005 ProofBatch0023 ProofBatch0069 ProofBatch0046 ProofBatch0067 ProofBatch0073 ProofBatch0057 ProofBatch0044 ProofBatch0051 ProofBatch0054 ProofBatch0009 ProofBatch0053 ProofBatch0035 ProofBatch0055 ProofBatch0063 ProofBatch0018 ProofBatch0024 ProofBatch0038 ProofBatch0052 ProofBatch0049 ProofBatch0012 ProofBatch0056 ProofBatch0026 ProofBatch0036 ProofBatch0059 ProofBatch0070 ProofBatch0022 ProofBatch0008 ProofBatch0016 ProofBatch0011 ProofBatch0039 ProofBatch0064 ProofBatch0006 ProofBatch0037 ProofBatch0071 ProofBatch0020 ProofBatch0058 ProofBatch0001 ProofBatch0007 ProofBatch0061 ProofBatch0034 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0019 ProofBatch0041 ProofBatch0003 ProofBatch0028 ProofBatch0045 ProofBatch0027 ProofBatch0072 ProofBatch0010 ProofBatch0033 ProofBatch0025 ProofBatch0031 ProofBatch0017 ProofBatch0032 ProofBatch0066 ProofBatch0065 ProofBatch0060 ProofBatch0062.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics.ffi Require ffi.

Module QXn.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import QaA4 Qayn QayO QNs QhO.
Definition YnK {F}(x u:state 64 F)tx:=
Yj u tx 16=Yj x tx 16 /\forall aw,Yj x tx 16=Word aw ->
forall off,List.In off[0;8;32;40;48;80] ->Yj u aw off=Yj x aw off.
Lemma Y83 {F}(x u:state 64 F)bs tx msg fence first owns:
YZ u bs tx msg fence first owns ->YnK x u tx ->
forall h r,Yo x h ->Ybb x h r ->Yj x tx 16=Word(Yv r) ->Yas r=20 ->
exists top,Ybb u top r /\Yj u tx 16=Word(Yv r).
Proof.
intros(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & Group & _) (Slot & Fields)h r H R Aw Width.
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj u tx 16=Word(Yv q))in Field.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group q Iq))as Q.
assert(Address:Yv q=Yv r)by congruence.
assert(D:YAQ u(Yv r)=YAQ x(Yv r)).
{ unfold YAQ,YMC;repeat rewrite(Fields _ Aw)by(cbn;tauto);reflexivity. }
assert(q=r)by(rewrite <-(Yqh u top q Q),Address,D;exact(Yqh x h r R));subst q.
exists top;split;[exact Q|congruence].
Qed.
End QXn.

Module QaBB.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Lemma YfAM parts records zones base len cell:
Ycr parts records zones base len ->YA base len cell ->
Ycr parts records zones cell 8.
Proof.
intros((q & cap & Known & Lower & Upper) & Recs & Lists)(L & H).
split;[exists q,cap;split;[exact Known|split;lia]|split].
- intros ad I;destruct(Recs ad I);unfold YS in *;lia.
- intros ad k p n I Z;destruct(Lists ad k p n I Z);unfold YS in *;lia.
Qed.
Definition Yfl0 {F}(s:state 64 F)tx(cell:word 64):=
cell=(tx+n2w 16)%w \/exists aw off,Yj s tx 16=Word aw /\List.In off[0;8;32;40;48;80] /\cell=(aw+n2w off)%w.
Lemma Yj08 {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:
YxM s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->
Yfl0 s tx cell ->
YxM s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads & IX)Field.
destruct Regions as(Bs & Tx & Pivot & Buf & Key).
assert(Slot:forall b len off,Ycr parts records zones b len ->off+8<=len ->
Ycr parts records zones(b+n2w off)%w 8).
{ intros b len off Protected Fit;apply(YfAM _ _ _ b len _ Protected).
destruct Protected as((q & cap & Known & L & E) & _).
pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known)as(Q & Size & Top).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Region:Ycr parts records zones cell 8).
{ destruct Field as[->|(aw & off & Row & Off & ->)];[apply(Slot _ _ _ Tx);lia|].
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybg s tx _ _ spec T Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj s tx 16=Word(Yv q))in Field;rewrite Row in Field;injection Field as ->.
assert(In:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
apply(Slot _ 88 _(Sep q In _ _(or_introl(conj eq_refl eq_refl))));cbn in Off;lia. }
exists hp,parts,records,zones,old,fresh,ix;do 18(split;[shelve|]). Unshelve. all:try assumption.
exact(conj Bs(conj Tx(conj Region(conj Buf Key)))).
Qed.
End QaBB.

Module Qazl.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Theorem Yaih {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcF u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\forall a,Yct key 20 a ->exists base len,parts base len /\YA base len a) ->
exists top more rs zs,w2n hp<=w2n top<=w2n Yy /\YoA hp parts records zones more rs zs /\
YcF z top dir more rs zs /\
forall base len a,Ycr parts records zones base len ->YA base len a ->memory z a=memory u a.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ysj));apply in_map_iff;exists(f,cmd);auto. }
assert(Body:List.In cmd YYT).
{ change(List.In cmd(map snd Ysj));apply in_map_iff;exists(f,cmd);auto. }
destruct(YfAS start en u z cmd hp dir parts records zones rv Body M Base Root(Yn _ _ _ _ _ _ Build At)
Dir Al(proj2 Bound)ltac:(intros key K;destruct(Operand key K);auto)Run)as(top & more & rs & zs & Grow & Step & End).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|]]].
intros p len a Region Within;exact(YfAT start en b u z a hp dir parts records zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al Bound Operand(YfAM parts records zones p len a Region Within)).
Qed.
End Qazl.

Module QMW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiI QdJ QzI Qd2 QeU Qaq Qpv QahT Qc4 Qad QaL QaI QQ QG Qcg QJ Qaf QN QU QgC QmA Qazl QbT QXn.
Open Scope N_scope.

Theorem YkCA {F}(s t:state 64 F)hp top tab parts records zones packet bytes:
YcF s hp tab parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
Yo t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,Yea s hp tab parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->
let more:=YoK parts hp top in
YcF t top tab more records zones /\Ycr more records zones packet bytes.
Proof.
intros D M Dom End Ptr Grow Low High Name Frame more.
split;[apply(YoN s t hp top tab parts more records zones D M Dom End Ptr ltac:(lia) (or_intror(conj eq_refl Grow))Name Frame)|].
split;[exists hp,(w2n top-w2n hp);split;[right;auto|lia]|].
destruct D as(_ & _ & _ & Bounds & _ & Cat);destruct Cat as[_ Rows _ _ _ Lim].
split.
- intros ad I;destruct(Rows ad I)as(q & cap & Known & Lower & Upper);specialize(Bounds q cap Known);left;lia.
- intros ad k q cap I R;specialize(Lim ad k q cap I R);left;lia.
Qed.

Lemma YbNT {F}(s t:state 64 F)hp top tab parts records zones more rs zs packet bytes:
YcF s hp tab parts records zones ->Ycr parts records zones packet bytes ->
YoA hp parts records zones more rs zs ->YcF t top tab more rs zs ->
Ycr more rs zs packet bytes /\
forall b len,Yea t top tab more rs zs b len ->YS b len packet bytes.
Proof.
intros D P Step Final.
destruct(proj1 P)as(q & cap & Q & L & U);destruct D as(_ & _ & _ & B & _);specialize(B q cap Q).
pose proof(YVE hp _ _ _ _ _ _ _ _ P ltac:(lia)Step)as Next.
split;[exact Next|];destruct Next as(Cover & Rows & Zones);destruct Final as(_ & _ & _ & _ & _ & Cat).
exact(YA7 t top tab more rs zs packet bytes Cat Cover Rows Zones).
Qed.
End QMW.

Module QhX.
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
Definition YSj {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes(extra:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> YzA -> Prop):Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
Yo s hp /\YcF s hp directory segments records zones /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\
YcS s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)) ->Yay s hp r) /\
(forall r,List.In r(old++fresh) ->Ytz segments records zones r) /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) /\
Yas index=28 /\w2n arr+128<=w2n(Yv index) /\Yay s hp index /\
Yat(YLc bs tx(old++fresh))index /\Yat(fun b len=>b=buf /\len=64)index /\
Ytz segments records zones index /\Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell /\extra hp segments records zones /\
(forall b len,YV index b len ->YS b len packet bytes).

Theorem Yddf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> YzA -> Prop):
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall hp parts records zones old fresh,YcF s hp dir parts records zones ->
YPY parts records zones bs tx buf cell ->
List.Forall2(YaP s tx)tx_rows fresh ->
YcS s hp(Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top /\ YoA hp parts records zones more rs zs /\
YcF t top dir more rs zs /\
(forall base len a,Ycr parts records zones base len ->YA base len a ->memory t a=memory s a) /\
ending top more rs zs) ->
YSj t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads & IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top & more & rs & zs & Grow & Step & End & Keep & Next).
assert(Below:forall b len,Ycr parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycr parts records zones b len ->Ycr more rs zs b len).
{ intros b len R;exact(YVE hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,Yay s hp r ->Ytz parts records zones r ->Yay t top r).
{ intros r(Base & W & Wide & Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs & Tx & Cell & Buf & Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* eapply Yki;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
* split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YauQ hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
Definition YlH {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:=
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun _ parts records zones=>Ycr parts records zones packet bytes).
Lemma Yc48 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:
YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX).
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[|exact IX];destruct Packet as(Cover & Rows & Zones);destruct Dir as(_ & _ & _ & _ & _ & Cat).
exact(YA7 s hp dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.
End QhX.

Module QOr.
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
Theorem YyX {F}(s:state 64 F)bs tx msg fence first hp owns:
YZ s bs tx msg fence first owns ->Yo s hp ->
exists old fresh warm,List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\List.Forall2(YaP s msg)message_access_rows warm /\
YcS s hp owns((old++fresh)++warm) /\forall(t:state 64 F)stop,Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exists old,fresh,warm;refine(conj Block(conj Tx(conj Warm(conj Gr _)))).
intros t stop Stop Al Span BG TG Dom Byte Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QOr.

Module QqU.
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
Import QOr QdL.
Import Qk2.
Definition YzQ {F}(s:state 64 F)hp parts records zones msg:=
Ycr parts records zones msg 176 /\
exists warm,List.Forall2(YaP s msg)message_access_rows warm /\
forall r,List.In r warm ->Ybb s hp r /\Ytz parts records zones r.

Lemma YaiY {F}(s:state 64 F)hp parts records zones msg:
YzQ s hp parts records zones msg ->
forall warm,List.Forall2(YaP s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb s hp r) ->
forall r,List.In r warm ->Ytz parts records zones r.
Proof.
intros(_ & ws & W & Group)warm B Ready r I.
assert(ws=warm)by(exact(Yg8 s hp hp msg _ _ _ W B(fun r J=>proj1(Group r J))Ready));subst warm;exact(proj2(Group r I)).
Qed.
Theorem Ya2S {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:
YcF s hp dir parts records zones ->YoA hp parts records zones more rs zs ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YzQ s hp parts records zones msg ->
(forall b len a,Ycr parts records zones b len ->YA b len a ->memory t a=memory s a) ->
YzQ t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg & warm & Bind & Items)Keep.
assert(Below:forall b len,Ycr parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycr parts records zones b len ->Ycr more rs zs b len).
{ intros b len R;exact(YVE hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base & W & Wide & Live) & Sep);split.
+ split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(fun b len a Seg=>Keep b len a(Sep b len Seg))).
+ intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End QqU.

Module QcXi.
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
Import QOr QdL.
Theorem YhW9 {F}(s t:state 64 F)bs tx msg fence first hp stop owns reg
parts records zones old fresh:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YcS s hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) ->
Ycr parts records zones bs 80 ->Ycr parts records zones tx 72 ->
Ycr parts records zones msg 176 ->
(forall warm,List.Forall2(YaP s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb s hp r) ->
forall r,List.In r warm ->Ytz parts records zones r) ->
(forall b len a,Ycr parts records zones b len ->YA b len a ->memory t a=memory s a) ->
YZ t bs tx msg fence first owns.
Proof.
intros Tables H Top Al Grow BG TG Dom Byte B T Group Sep Bs Tx Msg Heat Keep.
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os & fs & ws & Block & Tr & W & Gr & Recover).
assert(Part:forall r,List.In r(os++fs) ->Ybb s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;apply(Recover t stop Top Al Grow BG TG Dom Byte).
intros a[C|[C|[C|(r & b & len & I & Seg & C)]]];[exact(Keep _ _ a Bs C)|exact(Keep _ _ a Tx C)|exact(Keep _ _ a Msg C)|].
apply(Keep b len a);[|exact C];apply in_app_or in I as[A|Hot];[exact(Sep r A b len Seg)|].
exact(Heat ws W(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot b len Seg).
Qed.
End QcXi.

Module QaDM.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO QhW QdU.
Import QcXi QjO Qbn QaA QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qrw QbX Qba Qth.
Theorem YhvH {F}(start en b u z:state 64 F)bs tx msg fence first hp dir parts records zones owns reg old fresh
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YZ u bs tx msg fence first owns ->
YcF u hp dir parts records zones ->sourceBase<=w2n hp ->
List.Forall2(YaP u bs)(block_rows++[YaC])old ->
List.Forall2(YaP u tx)tx_rows fresh ->YcS u hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) ->
Ycr parts records zones bs 80 ->Ycr parts records zones tx 72 ->
Ycr parts records zones msg 176 ->
(forall warm,List.Forall2(YaP u msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb u hp r) ->
forall r,List.In r warm ->Ytz parts records zones r) ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\
forall a,Yct key 20 a ->exists base len,parts base len /\YA base len a) ->
YZ z bs tx msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Tables Dir Low B T G Sep Bs Tx Msg Heat Operand.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build At))as Here.
pose proof(YN _ _(proj1 M)_ _ Here)as Code.
assert(Safe:YhO cmd=true /\keeps_key(strlit "bs")Ydm cmd=true /\keeps_key(strlit "ts")Yz1 cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;repeat split;reflexivity. }
destruct Safe as(Pure & Block & Tr).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & TxEnd & Fence & After & Top & _).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(stop & more & rs & zs & Grow & Step & End & Keep).
assert(Range:Yf4 u).
{ exists hp;split;[exact Ptr|exact(conj Low(conj Max Al))]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(cmd,u)
Here Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h & P & _ & _ & Align).
pose proof(proj1 End)as Final;unfold Yo in Final;rewrite Final in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(YhW9 u z bs tx msg fence first hp stop owns reg parts records zones old fresh
Tables Ptr Final Align Grow(Yao _ _(proj1 block_pointer_after_init)(cmd,u)Code Block _ _ Run)
(Yao _ _(proj1 message_transaction_pointer)(cmd,u)Code Tr _ _ Run)Dom Byte B T G Sep Bs Tx Msg Heat Keep).
Qed.
End QaDM.

Module Qes.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
YZ s bs tx msg fence first owns /\YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycr parts records zones packet bytes /\YzQ s hp parts records zones msg).
Lemma Yale {F}(u:state 64 F)tx hp old fresh reg parts records zones:
List.Forall2(YaP u tx)tx_rows fresh ->YcS u hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\
Ybb u h r /\Yj u tx 16=Word(Yv r)) ->
forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\
forall a,Yct key 20 a ->exists base len,parts base len /\YA base len a.
Proof.
intros Rows Group Sep Index. intros key K;destruct(Index key K)as(r & h0 & (Fit & Words) & R & Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj u tx 16=Word(Yv q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya6 u h0 hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;split;[exact Fit|intros a W;destruct(Words a W)as(p & l & Piece & C)].
destruct(proj1(Sep r Iq p l Piece))as(q & cap & Known & Lower & Upper);exists q,cap;split;[exact Known|unfold YA in *;lia].
Qed.
Theorem Yd78 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\
Ybb u h r /\Yj u tx 16=Word(Yv r)) ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Low(Tables & Cat)Index.
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>
Yale u tx hp old fresh reg parts records zones Rows Group Sep Index).
split.
- destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Packet & Heat) & IX).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Regions as(Bs & Tr & _).
eapply YhvH;[exact M|exact Base|exact Root|exact Target|exact Look|exact Build|exact At|exact Run|exact Tables|exact Dir|lia|exact B|exact T|exact G|exact Sep|exact Bs|exact Tr|exact(proj1 Heat)|exact(YaiY _ _ _ _ _ _ Heat)|exact(Operand _ _ _ _ _ _ _ T G Sep)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yae false)Y9v cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
eapply Yddf;[exact Cat|exact Dom|exact Byte|exact(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep(Packet & Heat).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))
as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+ exact(proj1(YbNT u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+ exact(Ya2S u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
Theorem Yg1P {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build Scan At Run Low Cat Rx Capture Retained.
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
refine(Yd78 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build Here Run Low Cat _).
intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(Y83 x u bs tx msg fence first owns(proj1 Cat)Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
Qed.



Theorem YYu {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YZ s bs tx msg fence first owns /\YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|apply Yc48];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qes.

Module Q18.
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
Theorem YaQY {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(p=buf /\len=64 \/p=YE bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[-> _]]];lia).
assert(WordFrame:forall b n a,YS b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YS;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:Ycr parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:YcF t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(YoN s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YA7 s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t hp r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Yc1 s hp index b k Ready S);lia. }
assert(HeatT:YzQ t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YaiY s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply Yki;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Q18.

Module QaE1.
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
Import Q18 Qdl QXn Qf8 Qa6 Qba QayO.
Definition YaLA {F}(s t:state 64 F)tx(row:record_table):=
Yj t tx(record_offset row)=Yj s tx(record_offset row) /\forall tab,Yj s tx(record_offset row)=Word tab ->
forall off,List.In off[0;8;32;40;48;80] ->Yj t tab off=Yj s tab off.

Lemma Ydc5 {F}(s t:state 64 F)tx spec:Yl t=Yl s ->YaLA s t tx spec.
Proof. intros E;split;[exact(f_equal(fun z=>Yj z tx(record_offset spec))E)|intros tab _ i _;exact(f_equal(fun z=>Yj z tab i)E)]. Qed.
Lemma YccW {F}(s u t:state 64 F)tx spec:
YaLA s u tx spec ->YaLA u t tx spec ->YaLA s t tx spec.
Proof. intros(A & B)(C & D);split;[exact(eq_trans C A)|intros tab T i I;exact(eq_trans(D tab(eq_trans A T)i I)(B tab T i I))]. Qed.
Lemma YLM spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. unfold tx_rows;intros I;repeat destruct I as[<-|I];cbn;try lia;contradiction. Qed.
Lemma YlBi {F}(s t:state 64 F)bs tx msg fence first owns p len spec:
List.In spec tx_rows ->
YZ s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
YaLA s t tx spec.
Proof.
intros Ms;pose proof(YLM spec Ms)as Fit;intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & _ & Rows & _ & Group & _)Own Size Low Write.
split;[unfold Yj;apply Write;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I.
destruct(Ybg s tx _ _ spec Rows Ms)as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(Yj s tx(record_offset spec)=Word(Yv q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:YV q(Yv q)88)by(left;auto).
pose proof(Ycu s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold Yj;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End QaE1.

Module QbXl.
Import Base.
Import words.
Import panSem.
Import QaO Qar Qbm QaI QbX Qaq Qa4 QZ QY Qad QaE1 QaT Qac Qaf.
Open Scope N_scope.

Definition YbL0 {F}(ref s:state 64 F)tx spec p:=
Yj s tx(record_offset spec)=Word p /\
forall a,YA p 88 a ->memory s a=memory ref a.

Lemma Yj8U {F}(ref s t:state 64 F)tx spec p:
Yl t=Yl s ->YbL0 ref s tx spec p ->YbL0 ref t tx spec p.
Proof.
intros Same;change(YbL0 ref(Yl s)tx spec p ->YbL0 ref(Yl t)tx spec p);now rewrite Same.
Qed.

Lemma YdLY {F}(ref s t:state 64 F)tx spec p:
List.In spec tx_rows ->w2n tx+72<=dimword 64 ->
(forall a,YA tx 72 a \/YA p 88 a ->memory t a=memory s a) ->
YbL0 ref s tx spec p ->YbL0 ref t tx spec p.
Proof.
intros Mem Bound Keep(Slot & Seen);split.
- unfold Yj in *;rewrite Keep;[exact Slot|left;unfold YA].
pose proof(YLM _ Mem);rewrite Yq by lia;lia.
- intros a C;rewrite(Keep a(or_intror C));exact(Seen a C).
Qed.

Lemma YbTo {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp spec p:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word p ->
w2n tx+72<=w2n hp /\w2n p+88<=w2n hp.
Proof.
intros(h & os & fs & Ptr & _ & _ & _ & TxFit & _ & _ & Bl & Tr & _ & Gr & _)H Mem Slot.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split;[exact TxFit|].
destruct(Ybg s tx _ _ spec Tr Mem)as(xs & q & ys & Eq & (_ & Q) & _).
rewrite Slot in Q;injection Q as ->.
assert(Member:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Gr q Member))as(L & _ & Wide & Live).
exact(proj2(proj2(YgU s hp _ _ _ _ Live L Wide(Yv q)88(or_introl(conj eq_refl eq_refl))))).
Qed.
End QbXl.

Module Q7u.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcD QsJ QaD QY QaI QaO QaT QbX QbXl QZ Qad.
Import ListNotations.
Open Scope N_scope.

Definition YLk {F}(s:state 64 F)tx log address:=
w2n tx+72<=w2n address /\w2n log+YH<=w2n tx /\
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj s tx 32=Word address /\Yaj s address 24(n2w 0) /\
forall off,List.In off[16;24;48;64] ->exists p,Yj s tx off=Word p /\Yd5 s p.

Theorem YbYm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp address:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YLk s tx log address ->YLk t tx log address.
Proof.
intros Group Heap Dom Keep Keys(Addr & Before & Zero & Journal & Cap & Slot & Num & Owners).
set(outer:=Build_record_table 32 20 24 8).
assert(Outer:List.In outer tx_rows)by(apply(List.nth_error_In _ 3%nat);reflexivity).
destruct(YbTo s bs pl rows n bo arr tx log builder hp outer address Group Heap Outer Slot)as(Tx & Out).
assert(Cell:forall b off,w2n b+off+8<=w2n hp ->Yj t b off=Yj s b off).
{ intros b off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Addr(conj Before(conj _(conj _(conj _(conj _(conj _ _))))))).
- rewrite Keys by(cbn;tauto);exact Zero.
- rewrite Keys by(cbn;tauto);exact Journal.
- rewrite Keys by(cbn;tauto);exact Cap.
- rewrite Cell by lia;exact Slot.
- split;[rewrite Dom;exact(proj1 Num)|rewrite Cell by lia;exact(proj2 Num)].
- intros off Member;destruct(Owners off Member)as(p & P & Root).
assert(Binding:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct Member as[<-|[<-|[<-|[<-|[]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 24 52 56 32)|
exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;cbn;tauto. }
destruct Binding as(spec & InR & E).
assert(Head:w2n p+88<=w2n hp).
{ apply(proj2(YbTo s bs pl rows n bo arr tx log builder hp spec p Group Heap InR ltac:(now rewrite E))). }
assert(Fit:off+8<=72)by(destruct Member as[<-|[<-|[<-|[<-|[]]]]];lia).
exists p;split;[rewrite Cell by lia;exact P|unfold Yd5 in *;rewrite Cell by lia;exact Root].
Qed.
End Q7u.

Module QdoP.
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
Import Qbt QEM QtI Ql8 Qi9 Qdv Qnc Qsi QzB QZp QiH Qf0 QaZ QaM QaB Qfe Qam Qbl Qad Qbo QbM QjN QaW QaQ QcE QOW QY QNI QU Qab QZ Qaw Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaBj QsJ Qah.
Local Example wrapper_result_rollback_globals:
forallb(fun k=>forallb(Qah.entry_ok k YbH9)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YjWf {F}(s t:state 64 F)msg ptr packet:
code s=Yi ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached Ybe s Yku post /\Yl post=Yl mid /\
Ya post(strlit "out")packet /\evaluate(Yku,post)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last /\Ya en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(YgP _ _ _ _(proj1 Ytt)_ _ _ _ _(reached_root Ybe s)Run)
as(route & last & Path & Visit & Slots & E).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route YqV Yjo s YdI route)in Steps.
destruct(YPy s route YdI msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YaKp(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as <-.
destruct(YcZ3 route last packet msg(YN _ _ C _ _ Visit)Out Arg
(YblK route last msg ptr _ Arg Read Low E)E)
as(en & mid & frame & post & Enter & Body & EnFrame & Message & At & Frame & Bind & Results).
destruct(Yjy _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(YCf s t(ValWord packet)C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YOo s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=Yaa packet(n2w 96))in *.
pose proof(Yn _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yo en stop)
by(change(Yo(Yl en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)
by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_result_rollback_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YBn key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbN _ _ _ _ Full).
- exact(QNI.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yl en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(Yn _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End QdoP.

Module QadP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj QatL Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC Qage QaA QrB Qsw QDw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Import Q7u QdoP QsJ.
Open Scope N_scope.

Theorem YdJo {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YLk s tx log address ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
YLk en tx log address /\
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg /\table_heap_frame s en packet stop /\
YaR en bs tx msg fence first(Yag owns packet stop) /\
YfN en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaR mid bs tx msg fence first(Yag owns packet stop) ->
YfN mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR t bs tx msg fence first(Yag owns packet stop) /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(YjWf s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(Y9E s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(YaKa s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YbYm s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaR post bs tx msg fence first(Yag owns packet stop)).
{ change(YaR(Yl post)bs tx msg fence first(Yag owns packet stop));rewrite Post;exact Mt. }
pose proof(Yzl mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yhr7 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(YaR(Yl t)bs tx msg fence first(Yag owns packet stop));rewrite Final;exact Lt.
- exact(Yzl last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End QadP.

Module QchB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcr Qc5 QsJ Qah QG QQ QN QT QJ.
Import ListNotations.
Local Fixpoint expand_callees(rounds:nat)(names:list funname):list funname:=
match rounds with
| O=>names
| S n=>expand_callees n(List.fold_left(fun seen f=>List.fold_left
(fun acc g=>if existsb(fun h=>bool_decide(h=g))acc then acc else g::acc)
(callees(Ym9 f))seen)names names)
end.
Local Definition YjyD:=Eval vm_compute in expand_callees 12[strlit "ext_code_of"].
Local Definition in_lookup f:=existsb(fun h=>bool_decide(h=f))YjyD.
Local Lemma YjkY:
List.Forall(fun k=>forallb(entry_ok k in_lookup)(functions guestAst)=true /\
keeps_key k in_lookup(Yh guestFn_ext_code_of)=true)
[journal_key;strlit "journal";strlit "journal_cap"].
Proof. repeat constructor;vm_compute;reflexivity. Qed.

Theorem Ybrn {F}(s t:state 64 F)res key:
code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->
List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C E InK;destruct(proj1(List.Forall_forall _ _)YjkY key InK)as(Entries & Body).
exact(Yao _ _ Entries(_,s)C Body _ _ E).
Qed.

Theorem Yduy {F}(s t:state 64 F)res:
code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof. intros C E;exact(Ybrn s t res journal_key C E(or_introl eq_refl)). Qed.
End QchB.

Module QaOD.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import Qch Qao QcR.

Import Qj8 QauB ProtectedGlobal Qah QqC QaU Qax.
Definition YdfH(p:prog 64):=negb(YcLZ p)&&negb(keeps_key journal_key(fun _=>true)p).
Definition Yej7:prog 64:=Assign Global journal_key(Const(n2w 0)).
Definition YbWK:prog 64:=Assign Global journal_key(Op asm.Add[Var Global journal_key;Const(n2w 1)]).
Definition YbWJ:prog 64:=Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]).
Lemma YiY1:forall p,List.In p(YeS YdfH QG.entry_call) ->
p=Yej7 \/p=YbWK \/p=YbWJ.
Proof.
change(forall p,List.In p ltac:(let xs:=eval vm_compute in(YeS YdfH QG.entry_call)in exact xs) -> p=Yej7 \/p=YbWK \/p=YbWJ).
intros p I;repeat destruct I as[<-|I];try contradiction;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Definition YcjG(g:fmap mlstring(panSem.v 64)):=exists n,FLOOKUP g journal_key=Some(ValWord n) /\w2n n<=YbC.
Theorem YeVX {F}(start:state 64 F):
code start=Yi ->YcjG(globals start) ->
(forall s,reached QG.entry_call start YbWK s -> YcjG(globals s) ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbC) ->
(forall s,reached QG.entry_call start YbWJ s -> YcjG(globals s) ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n) ->
forall p s,reached QG.entry_call start p s ->YcjG(globals s).
Proof.
intros C Init Inc Dec;apply(Ydxz[journal_key]YcjG).
- intros g h H(n & N & Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key journal_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YdfH p=true)by(unfold YdfH;rewrite Simple,Keeps;reflexivity).
destruct(YiY1 p(Yc9 YdfH _ _ _ _ C R M))as[->|[->| ->]];intros r t E Good Low Inv.
+ rewrite evaluate_eqn in E;cbn[Yej7 evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n2w 0);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
+ destruct(Inc s R Inv)as(n & N & Fit);rewrite evaluate_eqn in E;cbn[YbWK evaluate_body]in E.
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n+n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;change(YbC)with 524288 in *;change(dimword 64)with 18446744073709551616;lia.
+ destruct(Dec s R Inv)as(n & N & Pos);rewrite evaluate_eqn in E;cbn[YbWJ evaluate_body]in E.
assert(V:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n-n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);destruct Inv as(m & Q & Fit);rewrite N in Q;injection Q as <-;change(w2n n-1<=YbC);lia.
- exact Init.
Qed.
End QaOD.

Module QaPb.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QG4 QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import Qch Qao QcR.

Import Qj8 QauB ProtectedGlobal Qah QqC QaU Qax.

Import QiM QaOD.
Definition cap_key:=strlit "journal_cap".
Definition Yd6q(p:prog 64):=negb(YcLZ p)&&negb(keeps_key cap_key(fun _=>true)p).
Definition Yg4P:prog 64:=Assign Global cap_key(Const(n2w YbC)).
Example capacity_writer:YeS Yd6q QG.entry_call=[Yg4P].
Proof. vm_compute;reflexivity. Qed.
Definition YchD(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\w2n w<=YbC.
Lemma Ykr0 {F}(start:state 64 F):
code start=Yi ->YchD(globals start) ->
forall p s,reached QG.entry_call start p s ->YchD(globals s).
Proof.
intros C Seed;apply(Ydxz[cap_key]YchD).
- intros g h H(n & N & Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key cap_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:Yd6q p=true)by(unfold Yd6q;rewrite Simple,Keeps;reflexivity).
pose proof(Yc9 Yd6q _ _ _ _ C R M)as Site;rewrite capacity_writer in Site;destruct Site as[<-|[]].
intros r t E Good Low Inv;rewrite evaluate_eqn in E;cbn[Yg4P evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n2w YbC);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|apply N.le_refl].
- exact Seed.
Qed.
Theorem YeCL {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->
YcjG(globals t) /\YchD(globals t).
Proof.
intro D;split;exists(n2w 0);split;try solve[vm_compute;discriminate].
all:eapply(Ybqb _ _ guestAst s t false);[discriminate|exact D|vm_compute;reflexivity].
Qed.
End QaPb.

Module Qb9p.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 Qaqq QaR.

Import QBQ QaT QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import Parameters.
Import QBf QbSv Qc1 QaPb QcE QG Qat QaB QaY Qbs.
Definition Ycy7 {F}(p:prog 64):=forall(s t:state 64 F)rv,
evaluate(p,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Lemma YkKl {F} p q:falls_through p=true ->@Ycy7 F q ->@Ycy7 F(Seq p q).
Proof. intros Fall IH s t rv E;destruct(YaB p q s t rv Fall E)as(u & _ & Run);exact(IH u t rv Run). Qed.
Lemma YkKk {F} x sh f es q:@Ycy7 F q ->@Ycy7 F(DecCall x sh f es q).
Proof.
intros IH s t rv E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & u & Args & Look & Call & Rest & ->);exact(IH _ u rv Rest).
Qed.
Lemma YiSs {F}:@Ycy7 F(Yh guestFn_state_fresh_tx).
Proof.
unfold Yh;cbn[guestFn_state_fresh_tx body].
assert(End:@Ycy7 F(Seq(Assign Global journal_key(Const(n2w 0)))(panLang.Return(Const(n2w 0))))).
{ intros st fin rv E;destruct(YaB(Assign Global journal_key(Const(n2w 0)))_ st fin rv eq_refl E)as(u & A & B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _ <-;cbn[empty_locals set_locals set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
repeat first[exact End|apply YkKk|apply YkKl;[reflexivity|]].
Qed.

Lemma YcRp {F}(s t:state 64 F):code s=Yi ->
evaluate(fresh_tx_call,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run;destruct(YcW s t None _ _ Run)as(b & ls & rt & rv & fin & En & E & Frame & Loc).
destruct En as(vs & Args & L & Tick).
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact(YiSs _ fin rv E).
Qed.
End Qb9p.

Module QdoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qip Qcp QaW Qac Qbs Qgh Qa0 QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Import QAp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (YGX bs pl rows count bo arr tx log buf cell directory floor).
Theorem Yhwl {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Frames ObserveMark M W Seen Lo Hi A Witness Run.
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map(Tables & Catalog)SeenX Addr Mark.
destruct(YfAl x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(ObserveMark x y block Map(conj Tables Catalog)Addr Mark SeenX)). }
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaB(Y44 true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(Yjk _ _ _ _ Returned))as Before.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem YjXx input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Frames ObserveMark Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yhwl s t addr rv observe Frames ObserveMark
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group & Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yazp input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,Yea en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len Piece.
pose proof(Yun en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YaMO input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YaTM input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QdoQ.

Module QcEW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAp QrB QoD Qe4 QBX Qau QbN QC5 Qem Qrc QqY Qbo QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Import QdoQ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (YGX bs pl rows count bo arr tx log buf cell directory floor).

Theorem YjXo input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->observe x ->observe y) ->
(forall x y hp,active_catalog x ->Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Frames ObserveMark ObserveHeap Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yvf in Run,Site,Witness.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YjXx bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Frames ObserveMark(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out YfY b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yad _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(Ye1P start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
exact(ObserveHeap b mid hp B Ptr Keep SeenB).
Qed.
End ActiveAccountLookup.
End QcEW.

Module QcXj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QE9 QC0 Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw QqA Qym Qkb QaU QAp QrB QoD Qe4 QBX Qau QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Import QcEW Qm8 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (YGX bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Yrq := (Yh guestFn_get_code).

Theorem YjXp input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->observe x ->observe y) ->
(forall x y hp,active_catalog x ->Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->
(forall x y v,reached Yaq out Yrq x ->active_catalog x ->evaluate(Yrq,x)=(Some(panSem.Return v),y) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Frames ObserveMark ObserveHeap ObserveCode Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YjXo bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Frames ObserveMark ObserveHeap(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid & SeenMid).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(YdJA bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out
(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done & Words).
pose proof(ObserveCode code_entry post v(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ExternalCode.
End QcXj.

Module QchC.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import Qii.
Theorem YdgF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
(forall peer p a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->p<>tab ->
YA p 88 a ->memory t a=memory s a) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns G Member Slot M T K V Fit Query Run.
pose proof(proj1(Yba7 s t bs pl rows n bo arr tx log builder in_block row tab key value ret G Member Slot M T K V Fit Query Run))as Done.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds).
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
destruct(Yapa s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split.
2:{ split;[|exact W]. intros peer p x Mem Cell Diff InWord.
destruct(Ybg s tx _ _ peer Tx Mem)as(xs & q & ys & Eq & (_ & Sl) & _).
change(Yj s tx(record_offset peer)=Word(Yv q))in Sl.
rewrite Sl in Cell;injection Cell as <-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite <-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep(Yv q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto]. }
exact Done.
Qed.
End QchC.

Module QdoR.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qf8 Qaz.
Import alignment.
Import QchC.
Lemma YjCa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
(forall peer p target a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->Yj s tx 40=Word target ->p<>target ->YA p 88 a ->memory t a=memory s a) /\
forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Yct addr(record_key_size row)a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YdgF en fin bs pl rows n bo arr tx log builder false row(Yv item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done & Peers & Words).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split.
- intros peer p tar a Ip At Tar Diff C.
pose proof(proj2 Slot)as Field;change(Yj s tx 40=Word(Yv item))in Field.
rewrite Field in Tar;injection Tar as <-.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(Peers peer p a Ip);[change(Yj(Yl en)tx(record_offset peer)=Word p);now rewrite Entry|exact Diff|exact C].
- intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QdoR.

Module QbSw.
Import Base.
Import words.
Import panSem pan_commonProps.
Import QbX Qac0 QaT Qbb Qbn QbI QaI QY Qad.
Import QaO Qar.
Open Scope N_scope.

Theorem Ydgy {F}(s:state 64 F)bs pl rows n bo arr tx log builder i j a b p q:
YaV s bs pl rows n bo arr tx log builder ->
List.nth_error tx_rows i=Some a ->List.nth_error tx_rows j=Some b ->i<>j ->
Yj s tx(record_offset a)=Word p ->Yj s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h & os & fs & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Unique & _)A B Diff Slot Cell.
destruct(YCD _ _ _ i a Tr A)as(u & U & (_ & Su) & _).
destruct(YCD _ _ _ j b Tr B)as(v & V & (_ & Sv) & _).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in Unique;apply NoDup_app_remove_l in Unique.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Theorem Yfm0 {F}(s:state 64 F)bs pl rows n bo arr tx log builder a b p q:
YaV s bs pl rows n bo arr tx log builder ->
List.In a(block_rows++[YaC]) ->List.In b tx_rows ->
Yj s bs(record_offset a)=Word p ->Yj s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h & os & fs & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Unique & _)A B Slot Cell.
destruct(List.In_nth_error _ _ A)as(i & I);destruct(List.In_nth_error _ _ B)as(j & J).
destruct(YCD _ _ _ i a Bl I)as(u & U & (_ & Su) & _).
destruct(YCD _ _ _ j b Tr J)as(v & V & (_ & Sv) & _).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
pose proof(List.nth_error_In _ _ U)as Ou;pose proof(List.nth_error_In _ _ V)as Fv.
apply List.in_split in Ou as(xs & ys & Eq);rewrite Eq,<-app_assoc,map_app in Unique;cbn[map]in Unique.
intro Same;apply(List.NoDup_remove_2(map Yv xs)(map Yv(ys++fs))(Yv u)Unique).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;exact Fv.
Qed.
End QbSw.

Module QcXk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Q78 Qf8 QdoR QbX Qab QQ QN QT QJ Qaf Qad QY QZ QbI QaT Qmy Qaq Qbc Qaz.
Import QaO Qar QbSw QaE1 Qac0 Qbm.
Open Scope N_scope.

Theorem YiVL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder i peer p rv:
let buf:=YE bs in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
List.nth_error tx_rows i=Some peer ->i<>4%nat ->
Yj s tx(record_offset peer)=Word p ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
forall a,YA tx 72 a \/ YA p 88 a ->memory t a=memory s a.
Proof.
intros buf M G Sk Before End Ix Diff Slot Run a C.
pose proof(List.nth_error_In _ _ Ix)as Member;pose proof(YLM _ Member)as Off.
destruct(Yaaq s t buf rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data & _)|(u & mid & At & Key & Gl & Dom & Byte & Around & Write & Final & _)].
- now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Y2C s u bs pl rows n bo arr tx log builder G Before End Gl Dom Byte Around)as Gu.
pose proof G as(h & old & fresh & _ & _ & _ & _ & TxFit & _ & _ & _ & Tx & _ & Gr & _).
set(codeSpec:=Build_record_table 40 52 56 8).
destruct(YCD _ _ _ 4%nat codeSpec Tx eq_refl)as(row & AtCode & (_ & Mark) & _).
change(Yj s tx 40=Word(Yv row))in Mark.
pose proof(Ydgy s bs pl rows n bo arr tx log builder i 4%nat peer codeSpec p _ G Ix eq_refl Diff Slot Mark)as Ne.
destruct(YCD _ _ _ i peer Tx Ix)as(q & AtPeer & (_ & Pq) & _).
rewrite Slot in Pq;injection Pq as Pq.
assert(Seg:YV q p 88)by(rewrite Pq;left;auto).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;eapply List.nth_error_In;exact AtPeer).
pose proof(proj2(proj1 Gr q InQ)buf 64 p 88(active_key_region bs pl rows n bo arr tx log builder)Seg)as Apart.
assert(Bound:w2n tx+72<=dimword 64)by(pose proof(w2n_lt h);lia).
assert(Cell:forall off,off+8<=72 ->Yj u tx off=Yj s tx off).
{ intros off H;unfold Yj;apply Around;right;rewrite Yq by lia;lia. }
pose proof(YjCa u mid bs pl rows n bo arr tx log builder Mu Gu
ltac:(fold buf;pose proof(w2n_lt tx);lia)Key Write)as(_ & Peers & Records).
rewrite(f_equal fst Final:memory t=memory mid).
destruct C as[Rec|C].
+ rewrite(Records tx 72 a(or_intror(conj eq_refl eq_refl))Rec);apply Around;right;unfold YA in Rec;lia.
+ rewrite(Peers peer p(Yv row)a Member(eq_trans(Cell _ Off)Slot) (eq_trans(Cell 40 ltac:(lia))Mark)Ne C).
apply Around;unfold YA in C;unfold YS in Apart;lia.
Qed.
End QcXk.

Module QcXl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QBv Qx8 QdV QbX Qii QaT Qbb QaO Qbn Qas Qaz Qa9 Qac Qav QQ QG QN QT QJ Qaf QY Qar Qbm Qb5 QaI QU QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QC5 QchC QbSw.
Theorem YhWN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf
(block:bool)addr i peer p:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
List.nth_error tx_rows i=Some peer ->i<>0%nat ->Yj s tx(record_offset peer)=Word p ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y44 block,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
(forall a,YA p 88 a ->memory t a=memory s a) /\
(forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder M Group Ix Diff Peer Lo Near Addr Run.
set(row:=if block then YaC else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaC]else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yaj s base(record_offset row)(Yv r)).
{ destruct block;cbn[base specs]in *.
- destruct(Ybg s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(Ybg s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(YC5 kind)=Some(ValWord(Yv r))).
{ destruct block;cbn[kind base row]in *.
- exact(YAZ s "bs" bs 72(Yv r)Bs Slot).
- exact(YAZ s "ts" tx 8(Yv r)Ts Slot). }
change(evaluate(YC3 kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)by(exact Group).
assert(De:Yj en base(record_offset row)=Word(Yv r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,owns b len /\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yxd bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yv r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(YdgF en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Headers & Keep).
split;[exact Tables|split;[|exact Keep]].
intros a Within.
pose proof(List.nth_error_In _ _ Ix)as InP.
assert(Ne:p<>Yv r).
{ destruct block.
- intros E;apply(Yfm0 s bs pl rows n bo arr tx log builder row peer(Yv r)p Group Member InP(proj2 Slot)Peer);symmetry;exact E.
- exact(Ydgy s bs pl rows n bo arr tx log builder i 0%nat peer row p(Yv r)Group Ix eq_refl Diff Peer(proj2 Slot)). }
exact(Headers peer p a InP Peer Ne Within).
Qed.
End QcXl.

Module QdoS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QE9 QC0 Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw QqA Qym Qkb QaU QAp QrB QoD Qe4 QBX Qau QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Import QcEW Qm8 Qad.
Import QcXj QbXl QcXk QcXl QaO Qar QaT QY Qaq Qa4 QfW QfN Qae QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (YGX bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Yrq := (Yh guestFn_get_code).

Theorem YiH1 input ctxt s0 k out s t addr lower rv i spec p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
w2n bs<=w2n tx ->w2n bs<=w2n p ->Yj s tx(record_offset spec)=Word p ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YbL0 s t tx spec p.
Proof.
intros D start Out Site Catalog Bound Front Lo Near Addr U P Ix Nr Nc TxAfter PeerAfter Slot Run Time.
pose proof(List.nth_error_In _ _ Ix)as Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(proj2(YjXp bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv(fun x=>YbL0 s x tx spec p)
D Out Site Catalog Bound Front Lo Near Addr U P _ _ _ _ _ _ Run Time)).
- intros x y Same;exact(Yj8U s x y tx spec p Same).
- intros x y block Map(G & _)A E Seen.
destruct(YhWN x y bs pl rows count bo arr tx log buf block addr i spec p
Map G Ix Nr(proj1 Seen)Lo Near A E)as(_ & Head & Record).
pose proof G as(h & os & fs & _ & _ & _ & _ & TxFit & _).
apply(YdLY s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a[C|C];[exact(Record tx 72 a(or_intror(conj eq_refl eq_refl))C)|exact(Head a C)].
- intros x y hp(G & _)H Keep Seen.
destruct(YbTo x bs pl rows count bo arr tx log builder hp spec p G H Member(proj1 Seen))as(Tr & Head).
apply(YdLY s x y tx spec p Member ltac:(pose proof(w2n_lt hp);lia));[|exact Seen].
intros a[C|C];apply Keep;unfold YA in C;lia.
- intros x y val Here(G & _)E Seen.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Here))as Map.
destruct(YoV input ctxt s0 k out _ x D Out Here)as(owner & Bs & Sk).
pose proof G as(h & os & fs & _ & _ & _ & _ & TxFit & B & _);rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ x _ _ D Out Here B Sk)as Low.
apply(YdLY s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
exact(YiVL x y bs pl rows count bo arr tx log builder i spec p val Map G Sk ltac:(lia)ltac:(lia)Ix Nc(proj1 Seen)E).
- split;[exact Slot|intros;reflexivity].
- intros x y val Here(G & _)Ct E Seen.
pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
pose proof(Yn _ _ _ _ _ _ Out Visit)as Root.
destruct(YDr input ctxt s0 k out _ x D Out Visit)as(owner & nib & B & Nib & Nlo).
pose proof G as(h & os & fs & H & _ & High & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
destruct(YbTo x bs pl rows count bo arr tx log builder h spec p G H Member(proj1 Seen))as(Tr & Head).
apply(YdLY s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a C;apply(YjH x y a val(YN _ _(proj1 M)_ _ Root));[|exact E].
assert(Loc:w2n bs<=w2n a /\w2n a+8<=w2n h)by(destruct C as[C|C];unfold YA in C;lia).
exact(initialized_witness_word input ctxt s0 k x y h nib a lower val D Root H High ltac:(lia)Nib ltac:(lia)ltac:(lia)U P E Ct).
Qed.
End ExternalCode.
End QdoS.

Module QchD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QE9 QC0 Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw QqA Qym Qkb QaU QAp QrB QoD Qe4 QBX Qau QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Import QcEW Qm8 Qad.
Import QcXj QbXl QcXk QcXl QaO Qar QaT QY Qaq Qa4 QfW QfN Qae QZ.
Import QdoS QdD QdR Qco QcD QaI Qc9 Qbx Qa9 QbI Qb5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (YGX bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Yrq := (Yh guestFn_get_code).

Theorem YduK input ctxt s0 k out s t addr lower rv lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs<=w2n tx ->w2n tx+72<=w2n lo ->records_in_order s tx lo hi tx_rows ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\Yj t tx(record_offset spec)=Word p /\Yd5 t p /\Yaj t p 24(n2w 0).
Proof.
intros D start Out Site Cat Bound Front Lo Near Addr U P TxAfter First Fresh Run Time i spec Ix Nr Nc.
destruct(YaCE s tx lo hi tx_rows spec(List.nth_error_In _ _ Ix)Fresh)
as(p & stop & After & (Slot & Fit & keys & nodes & ord & half & Lay & _ & Empty & _) & End).
destruct(YiH1 bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv i spec p D Out Site Cat Bound Front Lo Near Addr U P
Ix Nr Nc TxAfter ltac:(lia) (proj2 Slot)Run Time)as(Found & Words).
assert(Word:forall off,off+8<=88 ->Yj t p off=Yj s p off).
{ intros off H;unfold Yj;apply Words;unfold YA;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
exists p;split;[lia|split;[exact Found|split]].
- unfold Yd5 in *;rewrite Word by lia;exact Empty.
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dom & Zero) & _).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|rewrite Word by lia;exact Zero].
Qed.
End ExternalCode.
End QchD.

Module QchE.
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
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import QsJ QchB Qb9p.
Import Qah Qba QY QchD QbSv Qu7 QdD Qcq QdR QaT QaD QeH Qbk QcD QaI QaO Qfj.
Theorem YkRi input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
w2n log+YH<=w2n tx /\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\Yj ready tx(record_offset spec)=Word p /\ Yd5 ready p /\Yaj ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0)) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys YkT ready /\
evaluate(YkT,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
lower<=clock ready /\w2n YF<=w2n bs /\Yah bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YczB start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(YxX,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YxX mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target & Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in *;rewrite(Yhv _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7Y input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(Y4T start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YRh true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(Ya4w start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YbLj bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables & _)WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(Ybaf input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done & SeenPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(Yduy ent post _(proj1 Mm)Call).
exact(YcRp sys mid(YN _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YRh true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap & groupOld & groupFresh & _ & _ & _ & GroupOrder & _ & _ & TxName & _).
destruct(YMe start sys mid M Base FreshSite Fresh)as(tx0 & stop & _ & Begin & Tname & _ & _ & _ & Rows0).
rewrite TxName in Tname;injection Tname as <-.
destruct(YdAY start sys mid M Base FreshSite Fresh)
as(key0 & tx0 & endp & log0 & outer0 & _ & _ & _ & _ & LogOrder & _ & _ & (Tname & _ & _ & _ & _ & _ & J0 & Cap0 & _) & _).
rewrite TxName in Tname;injection Tname as <-.
destruct journal_globals_fixed as[(_ & Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yao _ _ Fixed(_,sys)(YN _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
exists ready,last,tx,log,buf,directory,floor;split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(Ybrn ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(Yao _ _ Fixed(_,sys)(YN _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbC))).
rewrite(Ybrn ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split.
{ exact(YduK bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(YbNz mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact Zero|];split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YF<=w2n bs)by lia.
assert(Order:Yah bs tx)by(unfold Yah;lia).
destruct(YGX bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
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
End QchE.

Module Qajb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import Qabs QchE QbXl QaD QsJ QcD QaT QaO QaE1 QZ Qaq.
Local Example system_constructor_rollback_globals:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ye13 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address /\w2n log+YH<=w2n tx /\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj wrapper tx 32=Word address /\Yaj wrapper address 24(n2w 0) /\
forall off,List.In off[16;24;48;64] ->exists p,Yj wrapper tx off=Word p /\Yd5 wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
lower<=clock wrapper /\Ya wrapper(strlit "m")msg /\
w2n YF<=w2n bs /\Yah bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfN wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
Yj wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkRi input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & LogOrder & Journal & Cap & Headers & Zero & JournalName & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(YafW YFr YkT Yg0 ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(Yada input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbN _ _ _ _ From).
pose proof(QNI.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YcdQ ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(Y9E ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup & WCatalog).
pose proof(YaHT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YasZ _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent & Self & Path).
pose proof(YaED sys parent(proj1 Ms)Self)as <-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(Ybad start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\Yj wrapper tx(record_offset spec)=Word p /\Yd5 wrapper p /\Yaj wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p & Pos & Slot & Root & Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YbTo ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_ & Limit).
assert(KeepField:forall off,off+8<=88 ->Yj wrapper p off=Yj ready p off).
{ intros off H;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yj in *;rewrite Keep;[exact Slot|pose proof(YLM spec Mem);rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yd5 in *;rewrite KeepField by lia;exact Root|split].
+ rewrite Dom;exact(proj1 Count).
+ rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address & Pos & Slot & _ & Count).
exists address;refine(conj Pos(conj LogOrder(conj _(conj _(conj _(conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off[<-|[<-|[<-|[<-|[]]]]].
+ destruct(Empty 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1). }
split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qajb.

Module QakD.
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
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Import Q7u QadP Qajb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Theorem YkRm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YLk process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybe wrapper /\
evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybe wrapper Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned /\Yl fin=Yl last /\clock fin=clock last /\
lower<=clock mid /\
Ya before(strlit "out")packet /\Ya process(strlit "msg")msg /\Yg4 process msg te /\
Yah bs tx /\w2n YF<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfK process msg bs /\
YfN process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaR process bs tx msg fence first owns /\
(YaR mid bs tx msg fence first owns ->
YfN mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR returned bs tx msg fence first owns /\
YfN returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Ye13 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & Fields) & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(Y6O input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(Yage input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YdJo wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(Yzl call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(Y3n wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YBJ wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YNe wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(YYP wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yaj process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in *;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:Yg4 process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in *;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaN _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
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
split;[exact BodyTime|].
assert(TargetData:exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End QakD.

Module Qake.
Import Qbo.
Import Qad.
Import QOk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Import QbX QgJ QMu Qa2 Qab.
Import QaDL Q7u QsJ.
Local Definition Ye2C:=Ya6L++[journal_key;strlit "journal";strlit "journal_cap"].
Local Example rollback_open_names_kept:forallb opening_group_key Ye2C=true.
Proof. vm_compute;reflexivity. Qed.
Import QbA Qafu Qkj Qalr QaA QcK.
Import Qau Qmc Qj4 Qaw QA5 QjN Qe4 Qa1P Qa9s.
Lemma YdgE input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaV s bs pl rows n bo arr tx log builder ->
YLk s tx log address ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\YaV after bs pl rows n bo arr tx log builder /\exists hp,YLk after tx log address /\table_heap_frame s after hp hp /\(forall key,List.In key Ye2C ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,YcR s bs pl rows n bo arr tx log builder msg fence first ->Yc8 after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Old Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgP _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycl s)Run)as(b & z & Path & At & _ & E).
destruct(YrI _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(Yjy _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y8j L)as ->.
destruct(Ye4 v(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YauT 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(YYy _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbCT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YBe _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1z input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(Yb67 s b msg Path Msg)as(Bm & Mem).
assert(Fb:Yg4 b msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
destruct(YctL input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link & Env & Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(Yn _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YX9 e mid _ Body)as Spent.
pose proof(Y3X start e(lower+1)M(Yad _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YFR e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & Hi & _).
pose proof(proj1(YamZ e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycl s YnZ b)in Steps.
assert(Keys:forall key,List.In key Ye2C ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof rollback_open_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbD key _(Ybw key 10)YfI Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YGQ _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
pose proof G as(hp & old & fresh & H & Al & Hi & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y3n s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[|split;[exact Fr|split;[exact Keys|]]]].
{ apply(YbYm s after bs pl rows n bo arr tx log builder hp address G H(table_memory_domain _ _ _ _ Fr) (table_older_words _ _ _ _ Fr));[|exact Old].
intros key I;apply Keys;apply in_or_app;right;exact I. }
intros fence first Warm;set(owns:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Yb3J s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold Y8;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Ya6K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Qake.

Module Q68.
Import Qbo.
Import Qad.
Import QOk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Import QbX QgJ QMu Qa2 Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycl &&
call_global_check k(preserves_key k 10)YfI.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QbA Qafu Qkj Qalr QaA QcK.
Import QjN Qe4.
Import QaB Qad Qcl QhL Qci Qbo Qa1P Qa9s QaM Qr1 Qbl.
Import QzP Qpi.
Definition packet_read_layout {F}(s:state 64 F)bs bo out tab:=YhRk s bs bo out tab /\Yj0W s bs bo out tab.
End Q68.

Module Qcr4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QeL Qbl.
Definition YoO leaf allow:=YeM(fun q=>(arithmetic_read_only(arithmetic_reader 5)q ||leaf q)%bool)(YDL allow).
Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Variable leaf:prog 64->bool.
Hypothesis sites:forall q,leaf q=true ->YdX root start P q.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YlUR p:YoO leaf allow p=true ->YdX root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdX root start Lift p).
{ refine(YxF root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Pure|Write].
+ apply(Same x t);[exact(Ydf _(YbP 5)q Pure x t r(YN _ _(proj1 mapped_start)_ _ At)E)|exact L].
+ assert(Px:P x)by(apply Get;[exact(YbN _ _ _ _ At)|exact(reached_byte_order _ _ _ _ At)|exact L]).
destruct(Run q x r t At E)as(D & B);exists t;split;[exact(sites q Write x r t At Px E Flow)|auto].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbP 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qcr4.

Module QcEX.
Import Qbo.
Import Qad.
Import QOk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Import QbX QgJ QMu Qa2 Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycl &&
call_global_check k(preserves_key k 10)YfI.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QbA Qafu Qkj Qalr QaA QcK.
Import QjN Qe4.
Import QaB Qad Qcl QhL Qci Qbo Qa1P Qa9s QaM Qr1 Qbl.
Import QzP Qpi.
Import Q68 QdH QhJ Qbu Qay QbU QaH.
End QcEX.

Module QchF.
Import Qbn Q9b QaA Qaq.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QcP.
Import Qbf QaG.
Import Q9o Qcd Qjc QaDK.
Import QaKz Qamo QasJ QXN Qip QaC2 Qsz.
Import QKs QbF8 QaNj Qvd QbM.
Import QaHV Qew.
Import QbtR.
Import QiW Qei Qcg QdF QaW QfO QmM.
Import Qa1P Qarn QcT QfT QeE Qmy QcG Qlf Qd8 Qc8.
Import Qa9 Qbwk.
Import Q9m Qsi Qab Qaw QMu Qbt QtI Qf0 Qnc Qr1 Qbl.
Import QjN.
Import QalP Ql8.
Import Qa9s QEM QcE Qfe Qi9 QaQ.
Import Qbo QbW.
Import QaGv QaoM QaCC Qap QaGt Q68 Qa2 QaE.
Import QaF QaJ.
Import Qcr4 Qce QcEX Qy7 QfU QRT QND QkV Qbq Qbr Qbv ProtectedGlobal QaA Qah.
Definition YeoG(q:prog 64):=match q with Store a e=>Yavh a e|_=>false end.




Local Opaque YaF evaluate Yi.
End QchF.

Module Qahg.
Import Qbn Q9b QaA Qaq.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QcP.
Import Qbf QaG.
Import Q9o Qcd Qjc QaDK.
Import QaKz Qamo QasJ QXN Qip QaC2 Qsz.
Import QKs QbF8 QaNj Qvd QbM.
Import QaHV Qew.
Import QbtR.
Import QiW Qei Qcg QdF QaW QfO QmM.
Import Qa1P Qarn QcT QfT QeE Qmy QcG Qlf Qd8 Qc8.
Import Qa9 Qbwk.
Import Q9m Qsi Qab Qaw QMu Qbt QtI Qf0 Qnc Qr1 Qbl.
Import QjN.
Import QalP Ql8.
Import Qa9s QEM QcE Qfe Qi9 QaQ.
Import QbW.
Import QaGv QaoM QaCC Qap QaGt Q68 QaE.
Import QaF QaJ.
Import Qcr4 Qce Qy7 QRT QND QkV Qbq Qbr Qbv QaA.
Import Qbw QOU Q3J QbV Qa2 ProtectedGlobal Qah Qbo.
Import QfU QbL Qm7 QtS Qajm QJ Qbe Qcv QcEX QchF.
Import QiN Qajz Qag6 Qfc QdH QW8 QaK Qft.
Lemma Ybiy {F}(s:state 64 F):reached Yax s preparation s.
Proof.
assert(Site:reached Yax s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qahg.

Module QNi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Local Opaque Yi guestAst evaluate.
 
Theorem Ygx4 {F}(s t:state 64 F)r hp key value ret:
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(table_stride r)key(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r',Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv r'=Yv r /\Yas r'=Yas r /\table_stride r'=table_stride r /\YaM t stop r' /\
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(Yoy s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(Y8U s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))));
[exact(YpT t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(YaMf t X r hp stop ns ord AX BX Grown).
Qed.
Import QNd QNV QG4 QrK Qag.
 
Theorem YjlB {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yte s tx log ->mapped s ->Yo s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(exists top z fin,evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\
(forall outer,YaM s hp outer ->Ykv s log(w2n nj)hp outer ->Ykv z log(w2n nj+1)top outer) /\
YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\
code z=Yi /\Ya z(strlit "t")tab /\Ya z(strlit "key")key /\Ya z(strlit "value")value) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,YwP s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy) ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->Yte en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After(top & z & fin & Ev & Frame & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & Cz & Tz & Kz & Vz)QEq SetStep.
pose proof Rs as(hq & _ & _ & _ & Hq & Al & Lim & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YaRs s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YEL in Ev.
destruct(YaB(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1 & A1 & Rest).
destruct(Yfro z z1 nj Nz A1)as(Fz1 & Lz1 & Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m & Em & Er).
destruct(YbI _ _ z1 m None Em Logic.I)as(vs & p & ls & rt & v & u & Args & Lk & Run2 & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz,Vz;rewrite Tz,Kz,Vz in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YaHK in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "t",One);(strlit "key",One);(strlit "value",One)],[ValWord tab;ValWord key;ValWord value]))(dec_clock z1))in *.
assert(FrEn:Yl en=Yl(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YH<=w2n tx)by exact After.
assert(OHen:Yte en tx log).
{ refine(YdKi s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yl en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Vn:Ya en(strlit "value")value)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(Yk8p en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:YwP s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yo en top0 /\aligned 3 top0 /\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yl en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(SetStep en u v OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Vn Run2 Cu)as Qu.
destruct(YbjZ _ _ _ _ Er)as(Mu & Gu & Du & Bu & _).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem Ygew {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
mapped start ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yte s tx log ->Yo s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,YwP s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy) ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->Yte en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K V At Run Before After QEq SetStep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeC0 root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as(top & z & fin & Site & Ev & Frame & _ & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & PA).
apply(YjlB Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret Rs OH Ms Hs Cn Fit Before After);[|exact QEq|exact SetStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in *;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)),(PA(strlit "value")ltac:(cbn;tauto)).
exact(conj T(conj K V)).
Qed.
End QNi.

Module Qbeq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QOZ Qv2 QLt QGG Qim QEF QapY QFW Qaq QrK QZ Qbo QdL Qbf.
Local Opaque Yi guestAst evaluate.
 
Definition Yjvj {F}(s:state 64 F)(bs tx msg log a:word 64):=
YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YH a \/
exists hp r b len,Yo s hp /\Ybb s hp r /\YV r b len /\YA b len a.
Section Foot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yjvj s bs tx msg log a ->memory t a=memory s a.










 


End Foot.
End Qbeq.

Module QNA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import Qbeq QOZ Qv2 QLt QGG Qim QEF QapY QFW Qaq QrK QZ Qbo QdL Qbf.
Local Opaque Yi guestAst evaluate.
 
Definition live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf:word 64)(r:table_instance):=
(exists hp old fresh warm L,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
YtL s bs pl rows n bo arr tx log builder msg fence first L /\List.In r(L++(old++fresh)++warm)) \/
(exists hp off,Yo s hp /\List.In off[16;48;64] /\Yj s tx off=Word(Yv r) /\YaM s hp r) \/
(exists hp outer rws,Ym1 s tx hp log kbuf outer rws /\(r=outer \/List.In r rws)).
 
Definition Yazn {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf a:word 64):=
YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YH a \/
exists r b len,live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r /\YV r b len /\YA b len a.
Section WFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a.
Lemma YgZm r b len a:live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YV r b len ->YA b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem YfiB L:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YtL t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq & old & fresh & warm & Lay)Ext.
pose proof Lay as(Hq & _).
pose proof(Yc7 s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r & b & len & I & Sg & C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(YgZm r b len a);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:YcS t stop(YR bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(YgZm r b len x);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.






 


End WFoot.
End QNA.

Module QafN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QNA Qbeq QOZ Qv2 QLt QGG Qim QEF QapY QFW Qaq QrK QZ Qbo QdL Qbf.
Local Opaque Yi guestAst evaluate.
 
Definition YjWJ {F}(s:state 64 F)(tx log kbuf:word 64)(r:table_instance):=
(exists hp off,Yo s hp /\List.In off[16;48;64] /\Yj s tx off=Word(Yv r) /\YaM s hp r) \/
(exists hp outer rws,Ym1 s tx hp log kbuf outer rws /\(r=outer \/List.In r rws)).
Section AFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YH a ->memory t a=memory s a.
Hypothesis KeepRow:forall r b len a,YjWJ s tx log kbuf r ->YV r b len ->YA b len a ->memory t a=memory s a.








 




End AFoot.
End QafN.

Module QagW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.

Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import QNh QzN QaG.
Local Opaque Yi guestAst evaluate.
 
Theorem YkWW {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Yf5 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yv q<>Yv m) ->
List.In r items ->
Yo fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YS b len c k) ->
YA b len x ->memory fin x=memory en x) ->
Yv r'=Yv r ->Yas r'=Yas r ->table_stride r'=table_stride r ->Ybb fin stop r' ->
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r') ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\
YtL fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->Yv q=Yv r ->q=r).
{ intros q I E;exact(Ya6 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yv q=Yv r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yv q<>Yv r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(Ycu en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:YcS fin stop owns others).
{ apply(Yki en fin hp stop owns others(Ywe en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1 & L2 & L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:YcS fin stop owns(r'::others)).
{ apply(YbHw fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len /\YA b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YA in *;lia]. }
destruct Ow as(b & len & O & Cell);destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(YaP fin bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaP fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaP fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YaQ6 r r').
assert(UqO:forall q,List.In q old ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,YaQ6;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YaQ6;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yf5 fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YdDd en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(Ybuq fin bs r r' _ old Bo UqO Ea Eb Es)(Ybuq fin tx r r' _ fresh To UqF Ea Eb Es)(Ybuq fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(Ywe fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yv(rp x))Yv(fun q=>YcyL r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(Yc7 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybb fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yxw fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yxw fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yxw fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(Ywe fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(YcyL r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
Import Qv2 QafN QNA Qaq Qar Qad QdL Qbf Qu7 Qx2 Qqa Qj8 QaD.
 







 



 
Theorem Yc7u {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Yf5 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yv q<>Yv m) ->
List.In r items ->
Yo fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\Yv q<>Yv r /\YV q b len) ->
YA b len x ->memory fin x=memory en x) ->
Yv r'=Yv r ->Yas r'=Yas r ->table_stride r'=table_stride r ->Ybb fin stop r' ->
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r') ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\
YtL fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->Yv q=Yv r ->q=r).
{ intros q I E;exact(Ya6 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yv q=Yv r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yv q<>Yv r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(Ycu en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:YcS fin stop owns others).
{ apply(Yki en fin hp stop owns others(Ywe en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I'(conj Nq Seg))))))Cell). }
assert(Gnew:YcS fin stop owns(r'::others)).
{ apply(YbHw fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YA in *;lia. }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(YaP fin bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaP fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaP fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YaQ6 r r').
assert(UqO:forall q,List.In q old ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,YaQ6;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YaQ6;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yf5 fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YdDd en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(Ybuq fin bs r r' _ old Bo UqO Ea Eb Es)(Ybuq fin tx r r' _ fresh To UqF Ea Eb Es)(Ybuq fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(Ywe fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yv(rp x))Yv(fun q=>YcyL r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(Yc7 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybb fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yxw fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yxw fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yxw fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(Ywe fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(YcyL r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End QagW.

Module Qb2H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QNA Qbeq QOZ Qv2 QLt QGG Qim QEF QapY QFW Qaq QrK QZ Qbo QdL Qbf.
Import QafN.
Local Opaque Yi guestAst evaluate.
 
Section AFoot3.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YH a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yj s tx off=Word(Yv r) ->YaM s hp r ->
YV r b len ->YA b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,YfM rws ptr <->YfM prior ptr) ->
Yv outer=address ->Ym1 s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
YV r b len ->YA b len a ->memory t a=memory s a.






 


End AFoot3.
End Qb2H.

Module Qber.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Lemma Yfpl {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:
YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
forall tab key,Yvx s tx(Yv outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
(_ & _ & _ & _ & H & _ & _ & _ & (R & _ & Inner & _) & _)tab key Cases;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Cases as[(off & I & Slot)|[->|(src & I & <- & _)]].
- assert(Entry:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec & Isp & <-);destruct(YboN s tx _ _ spec tab Tr Isp Slot)as(r & Ir & <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base & Width & Wide & Contents).
exact(proj2(proj2(Ycu s hp _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl))))).
- exact(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(Yil s hp src _ _(proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
Qed.
End Qber.

Module Qbb2.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import Qch Qao QcR.

Import Qj8 QauB ProtectedGlobal Qah QqC QaU Qax.

Import QiM QaOD.
Import QaPb Qay2 QbhS QG4 Qge Qe4 Qkp Qbe QbSu QbjC Qag Qab.
Definition Yegb(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w YbC).




Definition YcU5 {F}(s:state 64 F):=
FLOOKUP(globals s)cap_key=Some(ValWord(n2w YbC)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbC.
Lemma YhhB {F}(s u:state 64 F)(deleting:bool):code s=Yi ->Yegb(globals s) ->
evaluate((if deleting then YaAG else QrK.journal_guard),s)=(None,u) ->YcU5 s.
Proof.
intros C(cap & Cap & Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(YaUF s u cap C Cap Run))|exact(proj2(YaBs s u cap C Cap Run))]. }
destruct Live as(n & N & Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma Yc6E {F}(s t:state 64 F)rv: mapped s ->Yegb(globals s) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return rv),t) ->YcU5 s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB QrK.journal_guard Y5K b last rv eq_refl Body)as(u & Guard & Tail).

assert(G:globals b=globals s)by(exact Gl).
unfold YcU5;rewrite <-G;exact(YhhB b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.

Lemma YkPQ {F}(s t:state 64 F)rv: mapped s ->Yegb(globals s) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return rv),t) ->Yx t=Yx s \/YcU5 s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).

destruct(YbFY _ _ b last rv Next Body)as[Same|(Visit & Work)].
- left;change(Yx(Yl t)=Yx s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(YaB YaAG Y97 b last rv eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold YcU5;rewrite <-G;exact(YhhB b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
End Qbb2.

Module Qbde.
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
Import QD5 QH4 Qgt Qah.
Lemma Ydn6:
forallb(entry_ok(strlit "journal_n")YQr)(functions guestAst) &&
keeps_key(strlit "journal_n")YQr(Yb34(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycxo {F}(s t:state 64 F)r value key target query val:
mapped s ->Ya s target(Yv r) ->Ya s query key ->Ya s val value ->
evaluate(YcsU target query val,s)=(None,t) ->
exists en fin rv,reached(YcsU target query val)s(Yh guestFn_jset)en /\Yl en=Yl s /\Yl t=Yl fin /\
Ya en(strlit "t")(Yv r) /\Ya en(strlit "key")key /\Ya en(strlit "value")value /\
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(YcW s t None _ _ Run)as(body & ls & rt & rv & fin & Entry & Body & Frame & _).
pose proof Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;split;[eapply reached_child;[constructor|eapply called_run;exact Entry]|];exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End Qbde.

Module QbfW.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Theorem Ykkf {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:
YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->Yv fresh=hp ->
(forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->Yj en(YgA log i)off=Yj s(YgA log i)off) ->
mapped en ->Yo en alloc ->w2n alloc<=w2n Yy ->w2n log+YH<=w2n alloc ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->Ya en(strlit "t")(Yv outer) ->
88<=w2n log ->YzD(Yh guestFn_jset)en log ->
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return ret),fin) ->
Ykv fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun(tab key:word 64)=>tab<>hp).
assert(Good:A(Yv outer)alloc).
{ pose proof(Yfpl s bs tx hp log buf outer rows msg fence first owns Group Dir(Yv outer)alloc(or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in *;lia. }
assert(Past:YrX en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key & Saved & Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(Yfpl s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(Yc6A en fin alloc log n(Yv outer)ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top & z & Site & Hp & Grow & Al & After).
intros i Lt E;destruct(After i Lt)as(a & k & v & Tab & _ & _ & Distinct);rewrite E in Tab;injection Tab as <-;exact(False_rect _(Distinct Id)).
Qed.
End QbfW.

Module Qbdf.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ QaJ.
Import QyX QrK.
Import QaHU Qar Qr3 Qbx Qa9.

Import Qch Qao QcR.

Import Qj8 QauB ProtectedGlobal Qah QqC QaU Qax.

Import QiM QaOD.
Import QaPb Qay2 QbhS QG4 Qge Qe4 Qkp Qbe QbSu QbjC Qag Qab.

Import Qad Qae Qbb2 Qay QaH.




Definition append_tail(deleting:bool):prog 64:=match(if deleting then YJ5 else YEL)with Seq _ tail=>tail|_=>Skip end.
Lemma YcHx {F}(s t:state 64 F)(deleting:bool)rv n:
code s=Yi ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate((if deleting then YJ5 else YEL),s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then YJ5 else YEL)=Seq YbWK(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(YaB YbWK(append_tail deleting)s t rv eq_refl E)as(u & Inc & Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[YbWK evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _(@Yvk F journal_key 16)_ Q(set_global journal_key(ValWord(n+n2w 1)%w)s)t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbdf.

Module QbhU.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Theorem Ydbb {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->Ym1 s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
exists en fin top rv,
mapped en /\reached Yo3 s(Yh guestFn_jset)en /\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\
Yo en top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbC /\
Ya en(strlit "t")(Yv outer) /\Ya en(strlit "key")addr /\Ya en(strlit "value")hp /\
YzD(Yh guestFn_jset)en log /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K(Sets & Dels)Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(YP _ _ _ _ Alloc M)as Mm.
destruct(Ycxo mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached Yo3 s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YzD(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof Ydn6 as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yc6E en fin rv Me ltac:(exists(n2w YbC);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:Yo en top)by(change(Yo(Yl en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _(conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(Yl en)=memaddrs s /\be(Yl en)=be s /\forall x,w2n x+8<=w2n hp ->memory(Yl en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
Qed.
End QbhU.

Module QdoT.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF.

Import Qay2 Qbzb.
Lemma YlEA {F} root(start s t:state 64 F)hp log n outer x y ret:
YaM s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbC ->w2n log+YH<=dimword 64 ->
Ya s(strlit "t")(Yv outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start Y5K s ->evaluate(Y5K,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=Yaa hp(n2w(Yas outer))in reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
YPn s z hp next log /\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yv outer)in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ygeg root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=Yas outer)by exact(YbIN s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma YlEH {F} root(start s t:state 64 F)hp log outer ret:
YaM s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv outer) ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin n,let next:=Yaa hp(n2w(Yas outer))in reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n Yy /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbC /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\YPn s z hp next log /\
forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=Yv outer)in *.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:YaM b hp outer)by(exact(Yhs s b hp outer Mem D0 B0 Row)).
destruct(YlEA root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdoT.

Module QbJv.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import Qkp QyX.
Import QrK QaC.
Import Qe4 QfZ QnG Qasf Qad Qik Qdl Qbc QaK7.

Import Qge Q8d QbD.
Import Qay2 Qc0.
Import alignment.
Import Qie Qcd Qae QdoT Qr3 Qar Qim.
Theorem Ybl9 {F} root(start s t:state 64 F)hp log outer key val ret:
YaM s hp outer ->let tab:=Yv outer in
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv n,let next:=Yaa hp(n2w(Yas outer))in reached root start(Yh guestFn_htab_set)en /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\w2n n<YbC /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\YPn s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=Yaa hp(n2w(Yas outer))).
destruct(YlEH root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)
as(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
destruct(YaB journal_increment(Seq YaWr(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in *.
assert(AtCall:reached root start YaWr u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaB YaWr _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QbJv.

Module Qcr5.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF Qbzb.
Import Qchz QaHq QbJu.
Theorem YeC1 {F} root(start s t:state 64 F)hp log n ret outer:
let tab:=Yv outer in
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaM s hp outer ->aligned 3 hp ->
Ykv s log(w2n n)hp outer ->88<=w2n log ->YzD root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ykv t log(w2n n+1)(Yaa hp(n2w(Yas outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ykv b log(w2n n)hp outer).
{ unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:YaM b hp outer)by(exact(Yhs s b hp outer Mem Dom Byte Row)).
destruct(YcR9 root start b last false YEL hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Bsize:w2n bytes=Yas outer)by exact(YbIN b hp outer bytes Rb Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(YdN8 root start z fin t YEL log(w2n n+1)(Yaa hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qcr5.

Module QdoU.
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
Import QbJv Qcr5 QaHq QaXO QEF QFW.
Theorem Ykkn {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yv src) ->
Yas src=32 ->YgQ s(Yv outer)bits(YfM prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+YH<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
Ykv s log(w2n n)hp outer ->YzD(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\Ykv t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=Yaa hp(n2w(Yas outer))).
destruct(Ybl9 _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;[left;lia|lia]. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YdN2 en fin next outer src prior key rv(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow)Q Me Te Ke Ve W(YUS s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top /\Yv r=Yv outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold Yo in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(YhL fin t top r Frame);exact(Yqf fin stop top r Ready(proj1 Order))|].
split;[change(YgQ(Yl t)(Yv r)bits(YfM(src::prior)));rewrite Frame;exact Own|].
split;[change(YTl(Yl t)r(src::prior));rewrite Frame;exact Index|].
pose proof(YeC1 _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:YaZj next outer top r).
{ destruct Form as[(-> & _)|(ns & ord & -> & _)].
- unfold YaZj;repeat split;intros;auto;lia.
- apply(YdRn fin next outer top ns ord(Yqf fin stop top _ Ready(proj1 Order)));lia. }
apply(YJ7 t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(Yc6g next outer top r k Line)|exact Keys].
Qed.
End QdoU.

Module QbtW.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QdoU QaYG QF6 QFW.
Theorem YlmH {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->Ym1 s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(YcT(table_arrays_at outer))(table_stride outer)addr(Yas outer)) ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
Ykv s log(w2n n)hp outer ->
forall next row fresh,Yo t next ->YaM t next row ->Yv row=Yv outer ->Yv fresh=hp ->Yas fresh=32 ->
Ykv t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(Ydbb s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YA b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yil s hp outer _ _ R S);unfold YA in Cell;lia. }
assert(Re:YaM en top outer)by(exact(Yqf en hp top outer(Yed s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:Ykv en log(w2n n)top outer).
{ apply(YJ7 s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(Y5L hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold Yj;apply Old;destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite Yq by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(YcT(table_arrays_at outer))(table_stride outer)addr(Yas outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold Yd5,Yj in *;rewrite(Seg(Yv outer)88);[exact Z|left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(Ykkn en fin top log outer fresh rows addr n rv Re H ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)J Cap
(YHK s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V)FW
(YUS s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia)N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:Yo fin next)by(change(Yo(Yl fin)next);rewrite <-Exit;exact Nt).
unfold Yo in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(Y4e t next next target row(proj1(YhL fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(Ykv(Yl t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End QbtW.

Module QdoV.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Theorem YlmF {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
forall fresh next,Yv fresh=hp ->Ykv t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K(Sets & Dels)Run fresh next Id.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(YP _ _ _ _ Alloc M)as Mm.
destruct(Ycxo mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached Yo3 s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YzD(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof Ydn6 as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yc6E en fin rv Me ltac:(exists(n2w YbC);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
change(Ykv(Yl t)log(w2n n+1)next fresh);rewrite Exit.
apply(Ykkf s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold Yj;change(memory(Yl en)(YgA log i+n2w off)%w=memory s(YgA log i+n2w off)%w);rewrite Entry;apply Old.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite Yq by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(Yo(Yl en)top);rewrite Entry;exact Ptr.
- lia.
- lia.
- rewrite Ge,G by(cbn;tauto);exact J.
- exact C.
- exact N.
- exact Target.
- exact Low.
- exact U.
- exact Body.
Qed.
End QdoV.

Module Qbrf.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import QdoV.
Theorem Yhcc {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
YUH s tx log(w2n n)hp rows ->forall fresh next,Yv fresh=hp ->w2n hp<=w2n next ->YUH t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r[<-|I].
- split.
+ destruct Group as(h & _ & _ & _ & P & _ & _ & _ & Tx & Fence & Msg & Bound & _);pose proof Dir as(_ & _ & _ & _ & Hp & _);unfold Yo in Hp,P;rewrite Hp in P;injection P as <-;rewrite Id;lia.
+ exact(YlmF s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order & Keys);split;[exact Order|];destruct Updates as(Sets & Dels).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(YP _ _ _ _ Alloc M)as Mm.
destruct(Ycxo mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached Yo3 s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YzD(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof Ydn6 as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yc6E en fin rv Me ltac:(exists(n2w YbC);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Inner & _) & _).
destruct(Inner r I)as(_ & _ & _ & Apart).
assert(Dist:Yv outer<>Yv r).
{ intro E;destruct(Apart _ _ _ _(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun(tab k:word 64)=>tab=Yv r ->YV5 next r k).
assert(Past:YrX en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->Yj en(YgA log i)off=Yj s(YgA log i)off).
{ intros off Size;unfold Yj;change(memory(Yl en)(YgA log i+n2w off)%w=memory s(YgA log i+n2w off)%w);rewrite Entry;apply Old.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk & Eq & Region);rewrite Key' in Eq;injection Eq as <-.
destruct Region as(z & B & C' & W & Z & Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:Yo en top)by(change(Yo(Yl en)top);rewrite Entry;exact Ptr).
destruct(Yc6A en fin top log n(Yv outer)rv A Me He ltac:(lia)ltac:(lia)
ltac:(rewrite Ge,G by(cbn;tauto);exact J)C N Target ltac:(intro E;contradiction)Past Low U Body)as(_ & _ & _ & _ & _ & _ & After).
change(Ykv(Yl t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a & k & v & Tab & Key' & _ & Region).
change(Yj fin(YgA log i)0=Word(Yv r))in Target';rewrite Target' in Tab;injection Tab as <-;exists k;exact(conj Key'(Region eq_refl)).
Qed.
End Qbrf.

Module Qbrg.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Theorem Yhcb {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC /\
YrX t log(w2n n+1)(Yvx s tx(Yv outer)rows).
Proof.
intros M Group Dir Hist Count Low T K(Sets & Dels)Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(YP _ _ _ _ Alloc M)as Mm.
destruct(Ycxo mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached Yo3 s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YzD(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof Ydn6 as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(Yc6E en fin rv Me ltac:(exists(n2w YbC);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:Yo en top)by(change(Yo(Yl en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(Ycqo _ _ en fin top log(Yv outer)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Target(reached_root _ _)Body)
as(z & last & next & len & R & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yl fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YcHx z last false rv n(YN _ _(proj1 Me)_ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:YrX en log(w2n n)(Yvx s tx(Yv outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->Yj en(YgA log i)off=Yj s(YgA log i)off).
{ intros off Size;unfold Yj;change(memory(Yl en)(YgA log i+n2w off)%w=memory s(YgA log i+n2w off)%w);rewrite Entry;apply Old.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;auto. }
destruct(Yc6A en fin top log n(Yv outer)rv(Yvx s tx(Yv outer)rows)Me He ltac:(lia)ltac:(lia)Je C N Target(or_intror(or_introl eq_refl))Past Low U Body)as(_ & _ & _ & _ & _ & _ & Out).
change(YrX(Yl t)log(w2n n+1)(Yvx s tx(Yv outer)rows));rewrite Exit;exact Out.
Qed.
End Qbrg.

Module Qbrh.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Theorem Yhcd {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->Ym1 s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
YwZ s log(w2n n)outer rows ->
forall row fresh,Yv row=Yv outer ->
YwZ t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(Ydbb s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YA b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yil s hp outer _ _ R S);unfold YA in Cell;lia. }
assert(Pre:YwZ en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->Yj en(YgA log i)off=Yj s(YgA log i)off).
{ intros off Size;unfold Yj;apply Old.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _)by lia;exact(Past i Lt). }
pose proof(Ye1U en fin top log n(Yv outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key
(Yqf en hp top outer(Yed s en hp outer R Dom Byte Seg)ltac:(lia))
(YUS s en hp outer _ _ R Dom Seg Owned)Pre Low Updates Ev)as Done.
change(YwZ(Yl t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(YgVg fin log(w2n n+1)outer rows row(fresh::rows)Done Id).
intros ptr(r & I & E & W);exists r;split;[right;exact I|auto].
Qed.
End Qbrh.

Module QdoW.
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
Import QbXj QD5.
Import QbNR QaYG.
Import Qb2E Qchx.
Theorem YkD8 {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yv src) ->
YaM s hp src ->Yd5 s(Yv src) ->Yat(YV src)outer ->
Yat(fun b n=>b=log /\n=YH)src ->w2n log+YH<=w2n hp ->
Yas src=32 ->YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Ybls,s)=(None,t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\
Yas row=Yas outer /\YaM t top src /\Yd5 t(Yv src) /\
Yat(fun b n=>b=log /\n=YH)row /\Yat(YV row)src /\
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)outer ->YaM t top peer /\Yat(YV peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YaCy s t outer(Yv src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Z|Q];[left;change(Yd5(Yl en)(Yv outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YgQ4 s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(YeCP en fin hp log outer key(Yv src)rv(YhL s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Shape & Peers).
assert(Frame:Yl fin=Yl t)by exact(eq_sym Exit).
assert(Top:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Hp).
unfold Yo in Top,P;rewrite P in Top;injection Top as <-.
assert(Eq:target=row)by exact(Y4e t top top target row(proj1(YhL fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(YhL s en hp peer Entry Before)Away Disj)as(Done & Sep).
exact(conj(YhL fin t top peer Exit Done)Sep).
Qed.
End QdoW.

Module Qbri.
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
Import QbXj QD5.
Import QH4.
Import QaMR QLc Qb2E QeH Qah Qba.
Import QdoW.
Theorem YeYL {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->YcS s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
owns log YH ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->
YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Yo3,s)=(None,t) ->
exists top row src,Yv src=hp /\Yas src=32 /\Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\Yas row=Yas outer /\YaM t top src /\Yd5 t(Yv src) /\
Yat(fun b n=>b=log /\n=YH)row /\Yat(fun b n=>b=log /\n=YH)src /\Yat(YV row)src /\
Ya t(strlit "inner")(Yv src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)outer ->YaM t top peer /\Yat(YV peer)row /\Yat(YV peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,YV outer b n ->YA b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(Yil s hp outer b n Row Seg);unfold YA in Cell;lia. }
assert(Q:Yd5 mid(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Z|Q].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Z|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yat(fun b n=>b=log /\n=YH)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yat(fun b n=>b=log /\n=YH)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yaj mid(Yv src)24(n2w 0))by(rewrite Addr;exact(YcsT s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YbqZ mid next src Ready Z)as(Src & Empty & _).
assert(Apart:Yat(YV src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(YkD8 mid t next log outer src prior key
(Yqf mid hp next outer(Yed s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(YUS s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair & Remain).
destruct(YcW mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:YaM mid next peer).
{ apply(Yqf mid hp next peer);[|lia];apply(Yed s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(Yil s hp peer b n Before Seg);unfold YA in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End & SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(Yil s hp peer b n Before Bs).
pose proof(Yc1 mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qbri.

Module QdoX.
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
Import QbXj QD5.
Import QbNR QaYG.
Import Qb2E Qchx.
Import QaIl.
Theorem Ylm4 {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun c len=>c=log /\len=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")ptr ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yv outer) ->YS b n log YH ->
evaluate(Ybls,s)=(None,t) ->forall x,YA b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(YaCy s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Z|Q];[left;change(Yd5(Yl en)(Yv outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(Yb1U en fin hp log outer key ptr rv(YhL s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yl t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YafM s hp outer b n Row Older)Cell).
- change(memory(Yl en)x=memory s x);rewrite Entry;reflexivity.
Qed.
End QdoX.

Module QbtX.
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
Import QbXj QD5.
Import QH4.
Import QaMR QLc Qb2E QeH Qah Qba.
Import QdoX.
Theorem YlmG {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->YcS s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
owns log YH ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yv outer) ->YS b n log YH ->
evaluate(Yo3,s)=(None,t) ->forall x,YA b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,YV outer b n ->YA b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(Yil s hp outer base len Row Seg);unfold YA in Cell;lia. }
assert(Q:Yd5 mid(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Z|Q].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Z|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yat(fun b n=>b=log /\n=YH)outer).
{ intros base len c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(Ylm4 mid t next log outer hp key b n
(Yqf mid hp next outer(Yed s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold YA in Cell;lia.
Qed.
End QbtX.

Module QsS.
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
Theorem YEO {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold YA in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem YjQI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
apply Write;lia. }
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(Yun s hp dir parts records zones floor Cat Floor b len Piece).
destruct(YmL s hp dir parts records zones Dir b len Piece)as(_ & _ & End);apply Write;lia. }
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yc1 s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(Yacm s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QsS.

Module QdoY.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Theorem YlmL {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
YwZ s log(w2n n)outer rows ->Ykv s log(w2n n)hp outer ->YUH s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(Yv outer) ->YS tx 72 log YH ->w2n buf+128<=w2n hp ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->YKX s hp outer addr ->
YzD Yo3 s log ->evaluate(Yo3,s)=(None,t) ->
exists fresh,Yv fresh=hp /\Yas fresh=32 /\Ya t(strlit "inner")hp /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC /\
YM3 t tx hp log buf(Yv outer)(fresh::rows)(w2n n+1) /\
YrX t log(w2n n+1)(Yvx t tx(Yv outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & _);pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YHK s hp log outer Row L)as Away;set(P:=fun(b:word 64)(n:N)=>b=log /\n=YH).
assert(G:YcS s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 Row)Away)|intros r q[<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YeYL s t hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)
Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,YA tx 72 x ->memory t x=memory s x).
{ exact(YlmG s t hp log outer addr P[]tx 72 Base Al G ltac:(intros c len[-> ->];lia)
Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->Yaj s tx off tab ->Yaj t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yao _ _(proj1 message_transaction_pointer) (Yo3,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Jf) (Yo3,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Cf) (Yo3,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:Ym1 t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(YhbG s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(Yhcb s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt & Room & Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite <-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+ exact(Yhcd s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+ exact(YlmH s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(Yhcc s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.
End QdoY.

Module QchG.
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
Import QanS Qbk3 QD5 Qc7 QaJ QaB Qat.
Import QGf Qbde.
Lemma YktW {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached YGT s Yazg en /\mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(Yazg,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M H Fit Run;unfold YGT in Run.
destruct(YPO _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & Continuation & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdK entry z(n2w 32)val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(Yo s p)in P;unfold Yo in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaB value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(YaB Yazg _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybi _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YP _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(Ysh b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem Ydd7 {F}(s t:state 64 F)hp row key ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "inner")(Yv row) ->Ya s(strlit "key")key ->
evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached YGT s(Yh guestFn_jset)en /\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
Yl t=Yl fin /\mapped en /\Ya en(strlit "t")(Yv row) /\Ya en(strlit "key")key /\Ya en(strlit "value")hp /\
globals en=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\
memaddrs en=memaddrs s /\be en=be s /\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(YktW s t hp ret M H Fit Run)as(u & last & Site & Mu & Loc & G & Span & Dom & Byte & Old & Write & End).
destruct(Ycxo u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Deep & Entry & Exit & Te & Ke & Ve & Body).
exists en,fin,rv;refine(conj(Qaa.Yn _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yl en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yl en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End QchG.

Module QcXm.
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
Import QDl QbJv Qcr5 QaHq QaXO QEF QFW.
Theorem Ygek {F}(s t:state 64 F)hp log outer key value n ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+YH<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
Ykv s log(w2n n)hp outer ->YzD(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n(Yaa hp(n2w(Yas outer)))<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\Ykv t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=Yaa hp(n2w(Yas outer))).
destruct(Ybl9 _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;[left;lia|lia]. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd5 en(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Empty|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaM en next outer)by exact(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,YaZj next outer top r /\YaM fin top r).
{ assert(Same:YaZj next outer top outer)by(unfold YaZj;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(Yqf fin next top outer);[exact(proj2(YaGV en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(Y8U en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj Same(Yqf fin next top outer Keep More)).
+ unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);exact(conj(YdRn fin next outer top ns ord Moved More)Moved). }
destruct After as(r & Line & Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(Yo(Yl t)top);rewrite Frame;exact Pt|fold next;lia|exact(YhL fin t top r Frame Ready)|].
pose proof(YeC1 _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.

apply(YJ7 t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(Yc6g next outer top r k Line)|exact Keys].
Qed.
End QcXm.

Module Qcr6.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF Qbzb.
Import Qchz QaHq QbJu.
Theorem YdB7 {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=Yv target in
YaM s hp target ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaM s hp outer ->aligned 3 hp ->
Ykv s log(w2n n)hp outer ->88<=w2n log ->YzD root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ykv t log(w2n n+1)(Yaa hp(n2w(Yas target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ykv b log(w2n n)hp outer).
{ unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:YaM b hp outer)by(exact(Yhs s b hp outer Mem Dom Byte Row)).
destruct(YcR9 root start b last false YEL hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(TargetB:YaM b hp target)by exact(Yhs s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=Yas target)by exact(YbIN b hp target bytes TargetB Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(YdN8 root start z fin t YEL log(w2n n+1)(Yaa hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qcr6.

Module QdoZ.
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
Import QDl QbJv Qcr5 QaHq QaXO QEF QFW.
Import QcXm Qcr6 QBf Qx2 QaYG.
Theorem YjeJ {F}(s t:state 64 F)hp log outer key value n ret tx rows:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+YH<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
List.In outer rows ->(forall r,List.In r rows ->YaM s hp r) ->YUH s tx log(w2n n)hp rows ->YzD(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall top row,Yo t top ->YaM t top row ->Yv row=Yv outer ->
YUH t tx log(w2n n+1)top(row::YaB2 row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order & Keys).
destruct(Ygek s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)
as(stop & target & P & A & Grow & Target & R & Done).
unfold Yo in Pt,P;rewrite Pt in P;injection P as <-.
assert(Eq:target=row)by(exact(Y4e t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q[<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply Yb5c in Other as(In & Diff);destruct(Hist q In)as(OldOrder & OldKeys);split;[exact OldOrder|].
pose proof(YdB7 _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T(Ready q In)Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(YJ7 t t log(w2n n+1)(w2n n+1)(Yaa hp(n2w(Yas outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(Y5L _ q k top Reg);lia|exact Peer].
Qed.
End QdoZ.

Module QcXn.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QGf QchG QdoZ QcXm Qcr6 QaYG.
Theorem YlH3 {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->Ym1 s tx hp log buf outer rows ->List.In src rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbC ->88<=w2n log ->
Ya s(strlit "inner")(Yv src) ->Ya s(strlit "key")addr ->YKX s hp src addr ->
YzD YGT s log ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
Ykv s log(w2n n)hp outer ->YUH s tx log(w2n n)hp rows ->
forall top row,Yo t top ->YaM t top row ->Yv row=Yv src ->
Ykv t log(w2n n+1)top outer /\YUH t tx log(w2n n+1)top(row::YaB2 row rows).
Proof.
intros M Dir Ix Count Room Low T K Q(Sets & Dels)Run Outer Prior top row Pt Rt Id.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & Rows & _) & _).
destruct(Ydd7 s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=Yaa hp(n2w 32))in *;pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,YaM s hp r ->YaM en h r).
{ intros r Row;apply(Yqf en hp h r);[apply(Yed s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(Yil s hp r b len Row Seg);unfold YA in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yj en(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt Size;unfold Yj;apply Old;destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,Ykv s log(w2n n)hp r ->Ykv en log(w2n n)h r).
{ intros r Past;apply(YJ7 s en log(w2n n)(w2n n)hp h r r(N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(Y5L hp r k h Reg);lia|exact Past]. }
assert(U:YzD(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply Yn;eassumption).
destruct(Rows src Ix)as(Src & _ & Log & _);assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:YKX en h src addr).
{ destruct Q as[Z|(Alloc & F' & Sep)];[left|right].
- unfold Yd5,Yj in *;rewrite Old;[exact Z|].
pose proof(Yil s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:Yo fin top)by(change(Yo(Yl fin)top);rewrite <-Exit;exact Pt).
assert(Rf:YaM fin top row)by(exact(YhL t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,Yaa;apply aligned_align).
destruct(Prior src Ix)as(_ & OldSrc).
destruct(Ygek en fin h log src addr hp n rv(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C
(YHK s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N(Move src OldSrc)U Ev)as(stop & updated & Hs & _ & More & _).
unfold Yo in Hs;rewrite P in Hs;injection Hs as <-.
change(Ykv(Yl t)log(w2n n+1)top outer /\YUH(Yl t)tx log(w2n n+1)top(row::YaB2 row rows));rewrite Exit;split.
- pose proof(YdB7 _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia)Je C N Tab(Ready outer R)A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(YJ7 fin fin log(w2n n+1)(w2n n+1)(Yaa h(n2w(Yas src)))top outer outer(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(Y5L _ outer k top Reg);lia|exact Other].
- refine(YjeJ en fin h log src addr hp n rv tx rows(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C
(YHK s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+ intros q I;exact(Ready q(proj1(Rows q I))).
+ intros q I;destruct(Prior q I)as(OldOrder & Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End QcXn.

Module QcXo.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QGf QchG QaAO.
Theorem YlH2 {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->Ym1 s tx hp log buf outer rows ->List.In src rows ->Yas src=32 ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "inner")(Yv src) ->Ya s(strlit "key")addr ->
YzD YGT s log ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
YwZ s log(w2n n)outer rows ->YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC /\
YwZ t log(w2n n+1)outer rows /\YrX t log(w2n n+1)(Yvx s tx(Yv outer)rows).
Proof.
intros M Dir Ix Width Count Low T K(Sets & Dels)Run Past Hist.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & _) & Owned).
destruct(Ydd7 s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=Yaa hp(n2w 32))in *;pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:YzD(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply Yn;eassumption).
destruct(Yc6E en fin rv Me ltac:(exists(n2w YbC);split;[exact C|right;reflexivity])Ev)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->Yj en(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt Size;unfold Yj;apply Old;destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(Ycqo _ _ en fin h log(Yv src)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Tab(reached_root _ _)Ev)
as(z & last & next & len & Rz & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yl fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YcHx z last false rv n(YN _ _(proj1 Me)_ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+ assert(Seg:forall b len a,YV outer b len ->YA b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yil s hp outer _ _ R S);unfold YA in Cell;lia. }
assert(Pre:YwZ en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _)by lia;exact(Past i Lt)).
change(YwZ(Yl t)log(w2n n+1)outer rows);rewrite Exit.
exact(Ye1U en fin h log n(Yv src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key
(Yqf en hp h outer(Yed s en hp outer R Dom Byte Seg)ltac:(lia))
(YUS s en hp outer _ _ R Dom Seg Owned)Pre Low U Ev).
+ set(A:=Yvx s tx(Yv outer)rows).
assert(Pre:YrX en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab' & Key' & Saved & Allowed);exists a,k,v;rewrite !(Keep _)by lia;auto).
assert(Good:A(Yv src)h)by(right;right;exists src;auto).
destruct(Yc6A en fin h log n(Yv src)rv A Me He ltac:(lia)ltac:(lia)Je C N Tab Good Pre Low U Ev)as(_ & _ & _ & _ & _ & _ & Done).
change(YrX(Yl t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End QcXo.

Module QcXp.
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
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QcXe.
Import Qchx QaYG.
Theorem YlH4 {F}(s t:state 64 F)hp log outer inner pre post key ret:
let bits:=(n2w(Yas outer)*n2w 8)%w in
YaM s hp outer ->YaM s hp inner ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->Yat(fun b n=>b=log /\n=YH)inner ->
Yat(YV outer)inner ->mapped s ->Ya s(strlit "inner")(Yv inner) ->Ya s(strlit "key")key ->
(Yd5 s(Yv inner) \/Yoi(Yv inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcT(table_arrays_at inner))(table_stride inner)key(Yas inner)) ->
YgQ s(Yv outer)bits(YfM(List.app pre(inner::post))) ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists top updated,Yo t top /\aligned 3 top /\w2n hp+32<=w2n top<=w2n Yy /\YaM t top outer /\
Yv updated=Yv inner /\Yas updated=Yas inner /\YaM t top updated /\
YgQ t(Yv outer)bits(YfM(List.app pre(updated::post))) /\YTl t outer(List.app pre(updated::post)) /\
(forall peer,YaM s hp peer ->Yat(fun b n=>b=log /\n=YH)peer ->Yat(YV peer)inner ->YaM t top peer /\Yat(YV peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(YhmD s t hp ret M H Fit Run)as(u & last & Mu & Loc & Gl & Span & Dom & Byte & Old & Write & End).
set(next:=Yaa hp(n2w 32))in *.
destruct(YaCy u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Words:forall r,Ybb s hp r ->forall b len x,YV r b len ->YA b len x ->memory en x=memory s x).
{ intros r(Base & W & Wide & Rep)b len x S Cell.
change(memory(Yl en)x=memory s x);rewrite Entry;apply Old;pose proof(Ycu s hp _ _ _ _ Rep Base Wide b len S);unfold YA in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s |+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaM en next inner)by exact(Yqf en hp next inner(Yed s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:Yd5 en(Yv inner) \/Yoi(Yv inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcT(table_arrays_at inner))(table_stride inner)key(Yas inner)).
{ destruct Q as[Z|Res].
- left;unfold Yd5,Yj in *;rewrite(Words inner(proj1 Inner)(Yv inner)88);[exact Z|left;auto|].
pose proof(Yil s hp inner(Yv inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc & Fit' & Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(Yjlw en fin next log outer inner pre post key hp rv
(Yqf en hp next outer(Yed s en hp outer Row De Be Keep)ltac:(lia))Ri
ltac:(unfold Yo;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart
ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Qe(YUS s en hp outer _ _ Row De Keep Owned)Body)
as(top & updated & Pt & A & Grow & R & Id & Width & Done & O & I).
destruct(YeCP en fin next log inner key hp rv Ri
ltac:(unfold Yo;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Linked & Peers).
unfold Yo in Hp,Pt;rewrite Pt in Hp;injection Hp as <-.
assert(Eq:target=updated)by exact(Y4e fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n Yy)by lia;refine(conj A(conj Range(conj(YhL fin t top outer Frame R)(conj Id(conj Width(conj(YhL fin t top updated Frame Done)_)))))).
split;[change(YgQ(Yl t)(Yv outer)bits(YfM(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(YTl(Yl t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(Yqf en hp next peer(Yed s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved & ApartUpdated).
exact(conj(YhL fin t top peer Frame Preserved)ApartUpdated).
Qed.
End QcXp.

Module QcEY.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QcXn QcXo QGf QcXp.
Theorem Yfbp {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->Ym1 s tx hp log buf outer rows ->List.In src rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
YwZ s log(w2n n)outer rows ->Ykv s log(w2n n)hp outer ->YUH s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YS tx 72 log YH ->
Ya s(strlit "inner")(Yv src) ->Ya s(strlit "key")addr ->YKX s hp src addr ->
YzD YGT s log ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC /\
YM3 t tx hp log buf(Yv outer)rows(w2n n+1) /\
YrX t log(w2n n+1)(Yvx t tx(Yv outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & Rs & _);destruct(Rs src Ix)as(Src & (Width & _) & Log & Sep).
pose proof(Yil s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(Yil s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YHK s hp log src Src Log)as Away.
destruct(YlH2 s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt & Room & Ptr' & Hist').
destruct(List.in_split _ _ Ix)as(pre & post & Split).
destruct(YlH4 s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap(YHK s hp log outer Row L)
Away Sep M T K Query ltac:(rewrite <-Split;exact Owned)Run)as(top & row & Pt & A & Grow & R & Id & W & Linked & Own & Index & Rest).
assert(Registry:=YfgV rows src row Ix Id ltac:(congruence)Width).
destruct(YlH3 s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter & EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(YlnL s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->Yaj s tx off tab ->Yaj t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yao _ _(proj1 message_transaction_pointer) (YGT,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Jf) (YGT,s)(proj1 M)eq_refl _ _ Run)|exact(Yao _ _(proj2 Cf) (YGT,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::YaB2 row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+ refine(conj _(conj(Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
* rewrite Stable by(cbn;tauto);exact Ts.
* lia.
* lia.
* rewrite Stable by(cbn;tauto);exact J.
* rewrite Stable by(cbn;tauto);exact Cap.
* exact(YhbF s t hp top log buf outer rows src row SD Ix Id ltac:(congruence)R Linked Rest).
* rewrite Split;eapply YaIZ;[intros v Prev;exact(YkED pre src post row v ltac:(congruence)Prev)|exact Own].
+ eapply YgVg;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix' & Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End QcEY.

Module QbGg.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QdoY QcEY QCw QGf.
Theorem Ylnv {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->YZ s bs tx msg fence first owns ->Ym1 s tx hp log buf outer rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
YwZ s log(w2n n)outer rows ->Ykv s log(w2n n)hp outer ->YUH s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(Yv outer) ->YS tx 72 log YH ->w2n buf+128<=w2n hp ->
Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")addr ->YKX s hp outer addr ->
Ya s(strlit "key")key ->eval s YCp=Some(ValWord(n2w 1)) ->
YzD Yqn s log ->evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists fresh,Yv fresh=hp /\Yas fresh=32 /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=YbC /\
YM3 t tx hp log buf(Yv outer)(fresh::rows)(w2n n+2) /\
YrX t log(w2n n+2)(Yvx t tx(Yv outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Rsel:reached Yqn s YzI s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached Yqn s YGT u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached Yqn s Yo3 s).
{ pose proof(branch_run YCp Yo3(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))s(n2w 1)Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached Yqn s q st ->YzD q st log).
{ destruct Updates as(Sets & Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply Yn;eassumption. }
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YlmL s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query(Sub _ _ Rmiss)Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:YfM srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(Yil s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun(b:word 64)(n:N)=>b=log /\n=YH).
assert(G:YcS s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)(YHK s hp log outer R L))|intros r q[<-|[]][<-|[]];congruence]. }
destruct(YeYL s u hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)
as(_ & _ & created & Created & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _ & _ & _ & _ & Loc & _).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(YbC)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:YrX u log(w2n n+1)(Yvx u tx(Yv row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite <-Next in Actual,Pu,Ku,Iu.
destruct(Yfbp u t tx mid log buf row srcs(n+n2w 1)%w src key ret(YP _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold Ya;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt & Room2 & (stop & out & last & Reg' & More & Id' & D' & P' & K' & I') & Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj(eq_trans Id' Id)(conj D'(conj _(conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite <-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
End QbGg.

Module Qbpf.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QcXn QcXo QGf QcXp.
Import QbN QcEY QCw.
Theorem YcCJ {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->Ym1 s tx hp log buf outer rows ->List.In src rows ->
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) ->
YwZ s log(w2n n)outer rows ->Ykv s log(w2n n)hp outer ->YUH s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YS tx 72 log YH ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yv src)]) ->Ya s(strlit "key")addr ->YKX s hp src addr ->
YzD Yqn s log ->evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC /\
YM3 t tx hp log buf(Yv outer)rows(w2n n+1) /\
YrX t log(w2n n+1)(Yvx t tx(Yv outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q(Sets & Dels)Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(At:reached Yqn s YGT u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:YzD YGT u log)by(split;intros x R;[apply Sets|apply Dels];eapply Yn;eassumption).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv src))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv src))s)in *.
assert(T:Ya u(strlit "inner")(Yv src))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya u(strlit "key")addr)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(Yfbp u t tx hp log buf outer rows n src addr ret M(Ybay s u _ _ _ _ _ _ eq_refl Dir)Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qbpf.

Module QHF.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc QaWM.
Lemma Yui {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h & _ & _ & _ & H & A & Fit & _).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
apply(YEO s t bs tx msg fence first h h owns Runtime H);[unfold Yo;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|intros x _;rewrite(f_equal(@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End QHF.

Module QcEZ.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF.

Import Qay2 Qbzb.
Import Qag QG4 QbjC QbhS Qbdf Qj8.
Lemma Yhla {F} root(start s t:state 64 F)hp log n outer x y ret:
YaM s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbC ->w2n log+YH<=dimword 64 ->
Ya s(strlit "t")(Yv outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start Y97 s ->evaluate(Y97,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=Yaa hp(n2w(Yas outer))in reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
YPn s z hp next log /\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yv outer)in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(YfNJ root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=Yas outer)by exact(YbIN s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma YlEG {F} root(start s t:state 64 F)hp log outer ret:
YaM s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv outer) ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/exists z fin n,let next:=Yaa hp(n2w(Yas outer))in reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n Yy /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbC /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\YPn s z hp next log /\
forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YbFY root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(Yx(Yl t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaB YaAG Y97 b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaUF b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<YbC)in Room.
assert(V:reached root start Y97 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=Yv outer)in *.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:YaM b hp outer)by(exact(Yhs s b hp outer Mem D0 B0 Row)).
destruct(Yhla root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcEZ.

Module Qdo0.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF Qbzb.
Import Qchz QaHq QbJu.
Import QcEZ QbhS QbjC QG4 Qbdf Qj8 Qag.
Theorem Yjka {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=Yv target in
YaM s hp target ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaM s hp outer ->aligned 3 hp ->
Ykv s log(w2n n)hp outer ->88<=w2n log ->YzD root start log ->mapped start ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC /\Ykv t log(w2n n+1)(Yaa hp(n2w(Yas target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YbFY root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(Yx(Yl t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaB YaAG Y97 b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaUF b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y97 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:Ykv b log(w2n n)hp outer).
{ unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:YaM b hp outer)by(exact(Yhs s b hp outer Mem Dom Byte Row)).
destruct(YcR9 root start b last true YJ5 hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Rt:YaM b hp target)by exact(Yhs s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=Yas target)by exact(YbIN b hp target bytes Rt Tb Read).
split.
- destruct(Yhla root start b last hp log n target(Word x)(Word y)ret Rt Mb
ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room ltac:(pose proof(w2n_lt hp);lia)Tb Old V Tail)
as(z' & fin' & Seen & Pub' & Last & Cl' & Az & Sp & Names & _).
rewrite(f_equal(@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(YcHx z' fin' true ret n(YN _ _(proj1 Mstart)_ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite <-Bsize,n2w_w2n.
exact(YdN8 root start z fin t YJ5 log(w2n n+1)(Yaa hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qdo0.

Module Qdo1.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF.

Import Qay2 Qbzb.
Import Qag QG4 QbjC QbhS Qbdf Qj8.
Import QcEZ ProtectedGlobal.
Theorem Yjj4 {F}(s t:state 64 F)hp log outer ret:
YaM s hp outer ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv outer) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/Yo t(Yaa hp(n2w(Yas outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(YlEG _ s s t hp log outer ret Row M H Fit Bound J Cap T(reached_root _ _)Run)
as[Same|(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)YJ5=true)by(vm_compute;reflexivity).
unfold Yo;rewrite(f_equal(@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(Yaa hp(n2w(Yas outer))))).
rewrite(globals_check_sound k _(@Yvk F k 16)_ Q z last _(YN _ _(proj1 M)_ _ Site)Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdo1.

Module QaGw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QY QT QU QZ QaD Qge QbhS QG4 QQ Qab QfY Qac Qag Qaf QJ Qie Qbs Qgh QCQ QaG QN Qad Qam Qae.

Open Scope N_scope.

Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del")
[Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:
YJ5=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:
exists proto,FLOOKUP Yi(strlit "htab_del")=
Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma Yi8o {F}(s t:state 64 F):
evaluate(journal_increment,s)=(None,t) ->
exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as <-;exists x;reflexivity.
Qed.

Import QbM.
Theorem Ybko {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/exists en last value,
reached root start(Yh guestFn_htab_del)en /\
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
Yl t=Yl last /\ R en /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\
(forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\
(forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\
exists hp next,Yo s hp /\Yo en next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(Yae false)=FLOOKUP(globals s)(Yae false) /\
memaddrs en=memaddrs s /\be en=be s /\YPn s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(YeCy root start s t hp log ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)Log Cap Visit Run)
as[Early|(z & finish & next & Here & Pub & Exit & Al & Span & Names & Domain & Byte & Frame & Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(YaB journal_increment(Seq delete_call(panLang.Return(Const(n2w 0))))
z finish ret eq_refl Pub)as(u & Inc & Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(YaB delete_call(panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)
as(after & Call & End).
destruct(Yi8o z u Inc)as(count & ->).
set(u:=set_global(strlit "journal_n")count z)in *.
assert(NamesU:globals u=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z |+(strlit "journal_n",count)=
(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:Yo u next).
{ unfold Yo;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(YaRs s u bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
destruct(YcW u after None(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]Call)
as(body & ls & rt & value & last & Entry & Body & Return & _).
pose proof Entry as(vs & Args & Look & Clock).
assert(ArgsExact:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(Locals _(or_introl eq_refl)),(Locals _(or_intror(or_introl eq_refl))),Tab,Key in Args.
now injection Args. }
subst vs;destruct delete_decl as(proto & Decl).
pose proof(YN _ _(proj1 Map)_ _ AtCall)as Code.
pose proof(Yai u _ _ _ _ _ _ _ _ Code Decl Look)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(At:reached root start(Yh guestFn_htab_del)en)
by exact(reached_child _ _ _ _ _ _ AtCall(called_run _ _ _ _ _ _ _ Entry)).
assert(Inputs:Ya en(strlit "t")tab /\Ya en(strlit "key")key).
{ unfold lookup_code in Look;rewrite Code,Decl in Look.
lazymatch type of Look with context[if ?guard then _ else _]=>destruct guard in Look end;
[injection Look as <- <-;split;reflexivity|discriminate Look]. }
pose proof(Ycd u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(Yjk _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+ intros off Fit;unfold Yj;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
* left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ split.
* intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
* exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(Yae false)=FLOOKUP(globals s)(Yae false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem Yayf {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/exists en last value,
reached root start(Yh guestFn_htab_del)en /\
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
Yl t=Yl last /\ R en /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\
(forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\
(forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\
exists hp next,Yo s hp /\Yo en next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
memaddrs en=memaddrs s /\be en=be s /\YPn s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(Ybko root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Body & End & Live & Table & Operand & Fields & Keep & hp & top & Ptr & Stop & Al & Span & Bs & Ts & _ & _ & Dom & Byte & Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.

Theorem YgZ0 {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/exists en last value,
reached root start(Yh guestFn_htab_del)en /\
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
Yl t=Yl last /\ R en /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\
(forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\
(forall a,w2n Yy<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(Yayf root start s t bs pl rows n bo arr tx log
builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Eval & End & Live & Table & Operand & Fields & Keep & _)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End QaGw.

Module QchH.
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
Import Qr3 QrC Qoi Q6e QXu Qli.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QaGw QkQ Qag.
Theorem Ygeh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:
let bits:=(n2w(Yas outer)*n2w 8)%w in
Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->
(forall hp,Yo s hp ->YaM s hp outer) ->YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top /\aligned 3 top /\w2n top<=w2n Yy /\YaM t top outer /\
YgQ t(Yv outer)bits(YfM prior) /\YTl t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(Ybko _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Frame & _ & Te & Ke & _ & _ & hp & top & H & Ptr & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold Yx in Early;injection Early as Same Names;destruct Tables as(hp & xs & ys & zs & H & A & Fit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);specialize(Row hp H).
pose proof(Yhs s t hp outer Same D B Row)as R.
pose proof(YUS s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold Yo;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(YaBL t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YkGO en fin top outer prior rv(Yqf en hp top outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow))
(YUS s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R & V & Index).
assert(P:Yo fin top)by(unfold Yo;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(Yo(Yl t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(YhL fin t top outer Frame R)_))).
change(YgQ(Yl t)(Yv outer)bits(YfM prior) /\YTl(Yl t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End QchH.

Module QcE0.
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
Import Qr3 QrC Qoi Q6e QXu Qli.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QaGw QkQ Qag.
Import QchH Qx2 Qjo.
Theorem YjkS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
let bits:=(n2w(Yas outer)*n2w 8)%w in
Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")addr ->
Yo s hp ->Ya0x s hp log key outer prior ->YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Ya0x t top log key outer prior /\
YgQ t(Yv outer)bits(YfM prior) /\YTl t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R & JL & Old & Pair).
destruct(Ygeh s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap
(YHK s hp log outer R JL)M T K ltac:(intros h P;unfold Yo in H,P;rewrite H in P;injection P as <-;exact R)Owned Run)
as(top & Pt & Al & Fit & Row & Own & Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:w2n hp<=w2n top ->
(forall r,List.In r prior ->YaM t top r) ->
exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Ya0x t top log key outer prior /\
YgQ t(Yv outer)bits(YfM prior) /\YTl t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(Ybko _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold Yx in Early;injection Early as Same Names;unfold Yo in Pt,H;rewrite Names,H in Pt;injection Pt as <-.
apply Finish;[lia|intros r In;exact(Yhs s t hp r Same D B(proj1(Old r In)))].
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:Yo t next)by(change(Yo(Yl t)next);rewrite Exit;change(Yo fin next);unfold Yo;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold Yo in Same,Pt;rewrite Pt in Same;injection Same as <-.
assert(Prefix:forall r,YaM s hp r ->w2n log+YH<=w2n(Yv r) ->YaM en top r).
{ intros r Before Low;apply(Yqf en hp top r);[|lia];apply(Yed s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(Yil s hp r b len Before Seg).
pose proof(YHK s hp log r Before Low log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;[left;lia|lia]. }
pose proof(Yu7 en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df & _ & Bf & _).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q & _ & L & Sep).
apply(YhL fin t top r Exit);apply(Yed en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c & k & Cs & Start & End).
specialize(Sep c k b len Cs Seg);unfold YA in Cell;unfold YS in Sep;lia.
Qed.
End QcE0.

Module Qdo2.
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
Import Qr3 QrC Qoi Q6e QXu Qli.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QaGw QkQ Qag.
Import QchH Qx2 Qjo.
Import QaIl QcE0 Qu7 Qth QeH Qah.
Theorem YjkU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n tx+72<=w2n(Yv outer) ->mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")addr ->
Ym1 s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
forall x,YA tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K(Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned)Run.
intros x[Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yil s hp outer(Yv outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(Ybko _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:YaM en next outer).
{ apply(Yqf en hp next outer);[|lia];apply(Yed s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yil s hp outer b len R Seg).
pose proof(YHK s hp log outer R JL log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;[left;lia|lia]. }
pose proof(Yu7 en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yl t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(YafM s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YS in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia].
Qed.
End Qdo2.

Module QP5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QcT QY QT QU Qax Qak Qch Qbi Qdc QbD Qaf Qao QJ Qac QhG QN Q8m Qam.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:
clear_storage=Dec(strlit "outer")One(Ya7(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.

Local Definition YbXw(p:prog 64):bool:=
match p with DecCall k _ f[Var Local tab;Var Local key] (Seq(If(Cmp asm.Equal _ _) (panLang.Return _)panLang.Skip) (Seq(If(Cmp asm.NotLower _ _)_ _)_))=>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&
bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key")
|_=>false end.
Local Definition YcUP f:=bool_decide(f=strlit "jdel").
Local Definition YfD2:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition Ydnq(xs:list(exp 64)):bool:=
match xs with[Var Local tab;Var Local key]=>
bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr")
|_=>false end.
Definition Y7E(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>YcUP f|_=>false end.
Local Definition YfkL(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>YcUP f&&negb(Ydnq xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Definition Ybqn(p:prog 64):bool:=
match p with Seq a b=>Y7E a&&negb(Y7E b)|_=>false end.

Local Example delete_parent_checked:
forallb(YqF Y7E(fun _=>false))(functions guestAst)=true /\
forallb(YaE(YhI Y7E Ybqn)(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI Y7E Ybqn)(fun _=>true)clear_tail=true /\
Y7E clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma Ykr3 {F}(en s:state 64 F)site:
code en=Yi ->reached clear_tail en site s ->Y7E site=true ->
exists p,reached clear_tail en p s /\Ybqn p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl & Parents & Root & Off).
destruct(Ygb Y7E Ybqn(fun _=>false)Decl Parents
clear_tail en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Ybqn]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold Ybqn;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Local Example storage_clear_delete_checked:
forallb(YqF YbXw YcUP)(functions guestAst)=true /\
forallb(YaE(YhI YbXw(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI YbXw(fun _=>false))(fun _=>true)clear_storage=true /\
YbXw clear_storage=false /\YbXw journal_del=true /\
forallb(YaE YfkL clear_callee)(functions guestAst)=true /\
excludes_site YfkL clear_callee clear_storage=true /\
forallb(YaE Ybqn clear_callee)(functions guestAst)=true /\
scoped_slot(strlit "outer")Ybqn clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_del_decl:
FLOOKUP Yi(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma Yh3A xs:Ydnq xs=true ->xs=YfD2.
Proof.
unfold Ydnq;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.

Theorem YVF {F}(en s:state 64 F)tx:
code en=Yi ->reached clear_storage en journal_del s ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs en(tx+n2w 32)%w /\Yj en tx 32=Word tab /\
Ya s(strlit "t")tab /\Ya s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe & NoOther & Pres).
destruct(Ygb YbXw(fun _=>false)YcUP Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaT YfkL clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=YfD2).
{ apply Yh3A;destruct site;cbn[YJ]in Called;try contradiction;
destruct Called as[-> ->];change(negb(Ydnq args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:Y7E site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(YN _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Within)];[rewrite <-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(Ya7(strlit "ts")32)=Some ?v|-_ =>
destruct(Ybai en(strlit "ts")32 v Read)as(holder & tab & G & Access & Cell & ->)
end.
rewrite Tx in G;injection G as <-.
destruct(Ykr3(set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)
as(parent_site & ReachedParent & Parent).
pose proof(YbkF(strlit "outer")Ybqn clear_callee NoOther clear_tail Pres
(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
assert(Outer:Ya caller(strlit "outer")tab).
{ unfold Ya;rewrite Stable;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Outer in Args.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[key|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Lookup;rewrite Cs,journal_del_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst;inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(Ye4 key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.

Theorem Yh4k {F}(en s:state 64 F):
code en=Yi ->reached clear_storage en journal_del s ->
exists site caller,reached clear_storage en site caller /\Y7E site=true /\
Yl s=Yl caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(Ygb YbXw(fun _=>false)YcUP Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End QP5.

Module QchI.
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
Import Qr3 QrC Qoi Q6e QXu Qli.
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QaGw QkQ Qag.
Import QchH Qx2 Qjo.
Import QaIl QcE0 Qu7 Qth QeH Qah.
Theorem YjkT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n tx+72<=w2n(Yv outer) ->mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")addr ->
Ym1 s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,w2n hp<=w2n top /\Ym1 t tx top log key outer prior /\YTl t outer prior.
Proof.
intros Tables Lo Hi Order M T K(Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned)Run.
destruct(YjkS s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret
Tables Lo Hi J Cap M T K H Dir Owned Run)as(top & Pt & Al & Size & Done & Own & Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yil s hp outer(Yv outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite Yq by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(Ybko _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:YaM en next outer).
{ apply(Yqf en hp next outer);[|lia];apply(Yed s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yil s hp outer b len R Seg).
pose proof(YHK s hp log outer R JL log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;[left;lia|lia]. }
pose proof(Yu7 en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yl t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(YafM s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YS in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(SlotT:Yaj t tx 32(Yv outer)).
{ split;[rewrite Dom;exact Valid|unfold Yj in *;change(memory t x=panSem.Word(Yv outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf & Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(Yao _ _(proj1 message_transaction_pointer)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(Yao _ _(proj2 Jf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(Yao _ _(proj2 Cf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import QP5.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
End QchI.

Module Qb9q.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Theorem Yf0T {F}(s t:state 64 F)tx hp top log outer rows count:
w2n tx+72<=dimword 64 ->w2n log+YH<=dimword 64 ->count<=YbC ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->Yag6 s t tx log ->
YrX s log count(Yvx s tx(Yv outer)rows) ->
YwZ s log count outer rows ->Ykv s log count hp outer ->YUH s tx log count hp rows ->
YrX t log count(Yvx t tx(Yv outer)rows) /\
YwZ t log count outer rows /\Ykv t log count top outer /\YUH t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt Size;destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
unfold Yj;apply Frame;right;unfold YA;rewrite Yq by lia;lia. }
assert(Move:forall r,YaZj hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab & key & old & T & K & V & Cases).
exists tab,key,old;rewrite !(Word _)by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(YgUQ s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia)Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _)by lia;exact(Ptr i Lt)|split].
+ apply(YJ7 s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(Yc6g hp outer top outer key(Move outer))|exact Keys].
intros i off Lt[->| ->];apply Word;lia.
+ refine(Yd0F s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qb9q.

Module QbXm.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import Qdo0 Qdo1 Qdo2 QchI Qa6L Qag Qb9q.
Theorem Ygd6 {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:
Yak s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n tx+72<=w2n(Yv outer) ->mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")addr ->
Ym1 s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=YbC ->
YrX s log(w2n count)(Yvx s tx(Yv outer)rows) ->YwZ s log(w2n count)outer rows ->
Ykv s log(w2n count)hp outer ->YUH s tx log(w2n count)hp rows ->
88<=w2n log ->YzD(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,Yo t top /\w2n hp<=w2n top /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbC /\
((c=count /\top=hp) \/(w2n c=w2n count+1 /\top=Yaa hp(n2w(Yas outer)))) /\
Ym1 t tx top log key outer rows /\YrX t log(w2n c)(Yvx t tx(Yv outer)rows) /\
YwZ t log(w2n c)outer rows /\Ykv t log(w2n c)top outer /\YUH t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(YjkT s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top & Grow & Dt & Index).
pose proof D as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof Dt as(_ & _ & _ & _ & Ht & _).
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yo in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+ rewrite G;exact C.
+ refine(Yf0T s t tx hp hp log outer rows(w2n count)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=Yaa hp(n2w(Yas outer))).
{ destruct(Yjj4 s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold Yo in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=Yaa hp(n2w(Yas outer)))in *.
assert(Save:forall r,YaM s hp r ->Ykv s log(w2n count)hp r ->
FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<YbC /\Ykv t log(w2n count+1)top r).
{ intros r R Past;destruct(Yjka _ s s t hp log count ret outer r Row M H Fit ltac:(lia)Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End & Room & Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbC with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=YbC)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+ destruct(YgWR s t hp log count(Yv outer)ret(Yvx s tx(Yv outer)rows)M H Fit ltac:(lia)Log Limit C T(or_intror(or_introl eq_refl))Hist Low Updates Run)
as[Bad|(_ & _ & _ & _ & _ & _ & Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab & copied & old & W1 & W2 & W3 & Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold Yj;rewrite(YjkU s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct(YgWS s t hp log count(Yv outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
* split;[exact Ks|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End QbXm.

Module QazG.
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
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG Qdl QDy.
Lemma Yfbj {F}(s:state 64 F)hp r b n:
YaM s hp r ->YV r b n ->w2n(Yv r)<=w2n b.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End QazG.

Module QbSx.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbhR QapY QaHU QyX QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QEF.

Import Qay2 Qbzb.
Import Qag QG4 QbjC QbhS Qbdf Qj8.
Import QcEZ ProtectedGlobal.
Import Qie Qbb2.
Lemma Yb9o {F}(s t:state 64 F)hp log n tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(Ycqo _ s s t hp log tab ret M H Fit Bound J Cap T(reached_root _ _)Run)
as(z & fin & top & m & Site & Ev & Exit & Cl & A & Range & Nm & Room & G & _).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YcHx z fin false ret n(YN _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma YkQA {F}(s t:state 64 F)hp log n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(YkPQ s t ret M ltac:(exists(n2w YbC);split;[exact Cap|right;reflexivity])Run)
as[Same|(_ & m & Nm & Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
destruct(YeCy _ s s t hp log ret M H Fit Bound J Cap(reached_root _ _)Run)
as[Same|(z & fin & top & Site & Ev & Exit & A & Range & G & _)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YcHx z fin true ret n(YN _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End QbSx.

Module QaqP.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QcT QY QT QU Qax Qak Qch Qdc QbD Qac Qaf Qao QJ QN Qam.
Import QhG.

Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation setter := (Yh guestFn_htab_set).

Local Definition YbPM(p:prog 64):bool:=
match p with Dec a _ _(Dec b _ _(DecCall c _ f _(Dec _ _ _ _)))=>
bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&
bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition YfEr:=[Ya7(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition Ydnv(xs:list(exp 64)):bool:=
match xs with[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>
bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&
bool_decide(k=strlit "k")&&bool_decide(v=n2w 1)
|_=>false end.
Local Definition YfkM(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(Ydnv xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Example storage_clear_set_checked:
forallb(YqF YbPM is_set)(functions guestAst)=true /\
forallb(YaE(YhI YbPM(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI YbPM(fun _=>false))(fun _=>true)clear_storage=true /\
YbPM clear_storage=false /\YbPM setter=true /\
forallb(YaE YfkM clear_callee)(functions guestAst)=true /\
excludes_site YfkM clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example table_set_decl:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma Yh4h xs:Ydnv xs=true ->xs=YfEr.
Proof.
unfold Ydnv;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G & Off) & Name) & Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.

Theorem YZb {F}(en s:state 64 F)tx:
code en=Yi ->reached clear_storage en setter s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs s(tx+n2w 24)%w /\Yj s tx 24=Word tab /\
Ya s(strlit "t")tab /\Ya s(strlit "key")key /\Ya s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(Ygb YbPM(fun _=>false)is_set Decl Parents
clear_storage en s setter Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaT YfkM clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=YfEr).
{ apply Yh4h;destruct site;cbn[YJ]in Called;try contradiction;
destruct Called as[-> ->];change(negb(Ydnv args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[Ya7(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ya7(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(Ybai caller(strlit "ts")24 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(Ye4 key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End QaqP.

Module QcXq.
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
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH.
Import QGG Qdl QDy.
Import QazG QchI QaqP QaLe Qbe Qei Qag QaR Qba Qby Qah.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
End QcXq.

Module QaIJ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import QbW QGG QaO QaqP QwO QcXq Qb9q Qaqq Qah.
Definition Ybx7 {F}(s:state 64 F)tx hp log outer rows n:=
FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=YbC /\
YrX s log(w2n n)(Yvx s tx(Yv outer)rows) /\YwZ s log(w2n n)outer rows /\
Ykv s log(w2n n)hp outer /\YUH s tx log(w2n n)hp rows.
Theorem Ye3Z {F}(s:state 64 F)bs tx msg fence first owns hp spec r:
YZ s bs tx msg fence first owns ->Yo s hp ->List.In spec tx_rows ->
Yaj s tx(record_offset spec)(Yv r) ->Ybb s hp r ->Yat owns r.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)H I Sl Ready.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(YboN s tx _ _ spec _ Tr I Sl)as(q & Q & Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ & Apart).
assert(q=r)by exact(Ya6 s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End QaIJ.

Module Qdo3.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay2 QbhR QapY QaHU QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import Qcr0 Qchy QbJu Qab Qaa Qag QG4.

Import Qb9m QbSu QaHq Qcr1 QEF QFW QyX QZ QaL.
Import Qchz Qcm QaS QaXO.
Lemma Ygd9 {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:
let p:=if deleting then YJ5 else YEL in
mapped s ->88<=w2n log ->w2n log+YH<=dimword 64 ->n<=YbC ->YzD root s log ->
reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->
Yo z before ->w2n before<=w2n Yy ->Yo t after ->
Ykv z log n before row ->Ykv t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:YbIK p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(YdN8 root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:YaG(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(Yhk p z fin(w2n before)ret(YN _ _(proj1 M)_ _ Site)
ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)Floor Run)as(top & Ptr & Grow & _).
unfold Yo in Final;rewrite(f_equal(@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as <-.
intros i I Target;destruct(Keep i I Target)as(key & K & stop & A & B & L & R & Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem Yjlk {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaM s hp row ->aligned 3 hp ->
Ykv s log(w2n n)hp row ->88<=w2n log ->YzD(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ykv t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YjlE _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys).
exact(Ygd9 false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem YjkR {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaM s hp row ->aligned 3 hp ->
Ykv s log(w2n n)hp row ->88<=w2n log ->YzD(Yh guestFn_jdel)s log ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/Ykv t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(Yjj7 _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as[Same|(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys)];[left;exact Same|right].
exact(Ygd9 true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
End Qdo3.

Module Qcr7.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2 Qie.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import QaIJ Qdo3 QbSx Qb9q Qag.
Theorem Yesx {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:
let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in
mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->Ym1 s tx hp log buf outer rows ->
Ybx7 s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
Yvx s tx(Yv outer)rows tab hp ->
YzD body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
Yo t top ->(forall a,YA tx 72 a ->memory t a=memory s a) ->
exists c,(c=n \/w2n c=w2n n+1) /\Ybx7 t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C & Cap & Hist & Ptr & Keys & Inner)T K Good U Run Final Words.
destruct Dir as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yo in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(Yf0T s t tx hp hp log outer rows(w2n n)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap(N.le_refl _)Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbC).
{ destruct deleting;[destruct(YkQA s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C Run);tauto|exact(Yb9o s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count & Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbC with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:YrX t log(w2n n+1)(Yvx s tx(Yv outer)rows)).
{ destruct deleting.
- destruct(YgWR s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p & z & _ & _ & _ & _ & Done)];tauto.
- destruct(Yc6A s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p & z & _ & _ & _ & _ & Done);exact Done. }
assert(Save:forall r,YaM s hp r ->Ykv s log(w2n n)hp r ->Ykv t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(YjkR s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(Yjlk s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+ intros i I;destruct(Tables i I)as(q & copied & old & W1 & W2 & W3 & Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold Yj;rewrite Words;[exact Word|]. unfold YA;rewrite Yq by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct deleting.
-- destruct(YgWS s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(Ye1U s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
* split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End Qcr7.

Module Qcr8.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import Qge QGG QazG Qie QGZ.
Theorem Yged {F}(s t:state 64 F)tx hp next log buf outer rows n:
Ym1 s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+YH<=w2n tx ->
aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->
memaddrs t=memaddrs s ->be t=be s ->YPn s t hp next log ->
Ym1 t tx next log buf outer rows /\forall a,YA tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_ & _ & _ & _ & _ & _ & _ & _ & (R & Ord & Rs & _) & _).
assert(Tx:forall a,YA tx 72 a ->memory t a=memory s a)by(intros a[L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(Ybaz s t tx hp next log buf outer rows D TxEnd ltac:(unfold Yo;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Al Size ltac:(intros k[<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r & I & Seg)]]Cell;[exact(Tx a Cell)| |].
+ pose proof(Yil s hp outer b len R Seg);pose proof(Yfbj s hp outer b len R Seg);unfold YA in Cell;apply Mem;[left;lia|lia].
+ destruct(Rs r I)as(Rr & _ & Or & _);pose proof(Yil s hp r b len Rr Seg);pose proof(Yfbj s hp r b len Rr Seg);unfold YA in Cell;apply Mem;[left;lia|lia].
Qed.
End Qcr8.

Module QRu.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import Qge QGG QazG Qie QGZ.
Lemma Ycqk {F}(s t:state 64 F)hp next log r:
Ybb s hp r ->Yat(fun b n=>b=log /\n=YH)r ->
w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->YPn s t hp next log ->
Ybb t next r.
Proof.
intros(Base & W & Wide & Live)Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(Ylh s t hp next _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(Ycu s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End).
pose proof(Apart log YH b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold YA in Cell;unfold YS in Gap;[left;lia|lia].
Qed.
End QRu.

Module QchJ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import Qge QGG QazG Qie QGZ.
Import QbSx QaIJ Qcr7 Qcr8 QRu QwO.
Theorem YiH4 {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ym1 s tx hp log buf outer rows ->Ybx7 s tx hp log outer rows n ->
Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Ya s(strlit "value")val ->
Yvx s tx(Yv outer)rows tab hp ->YbeD s tx hp log outer rows ->
YzD(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\w2n c=w2n n+1 /\Ym1 t tx top log buf outer rows /\Ybx7 t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r & Target & Ready & Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(YCk _ s s t hp log(Yv r)addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K V(reached_root _ _)Run)
as(en & fin & rv & next & old & At & Ev & Exit & Cl & Te & Ke & Ve & Al & Size & Room & G & Dom & Byte & Mem).
destruct(Yged s en tx hp next log buf outer rows(old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:Ybb en next r).
{ refine(Ycqk s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:Yat(YdZy tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(Yg5d en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia)Re Sep Me Te Ke Ve Ev)as(top & Grow & Done).
pose proof(Ybay fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,YA tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(YF4 en fin next r addr val rv a Re(proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size)Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(YeZ _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(Yesx false s t tx hp top log buf outer rows n(Yv r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
destruct(Yb9o s t hp log n(Yv r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit(proj1 Hist)T Run)as(N & Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as <-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbC with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End QchJ.

Module QbSy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.

Import QH4 Qbs Qgt.
Import QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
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
Import QLt QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QagW Qv2 QKl Qar Qaq QdL Qbf Qie Qge Qmy QG Qj8 QaD Qqa QaG QQ.
Local Opaque Yi guestAst evaluate.
 
Theorem Ygeu {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(L++(old++fresh)++warm) /\Yv q<>Yv r /\YV q b len) ->
YA b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YCk root start s t hp log(Yv r)key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
set(G:=L++(old++fresh)++warm)in *.
assert(Ol:owns log YH)by(unfold owns,YR,Yag,Yda,Ybp,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YV q c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YV q c k ->YA c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1 & L2 & L3).
pose proof(proj2(proj1 Gr q I)log YH c k Ol Sg)as Sp.
apply Jf;unfold YA,YS in *;lia. }
assert(Gen:YcS en next owns G).
{ apply(Yki s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];
[apply Bnd;unfold owns,YR,Yag,Yda,Ybp;left;left;left;split;reflexivity|apply Bnd;unfold owns,YR,Yag,Yda,Ybp;left;right;split;reflexivity|apply Bnd;unfold owns,YR,Yag,Yda,Ybp;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:Yat(fun c k=>c=b /\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,YR,Yag,Yda,Ybp;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,YR,Yag,Yda,Ybp;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,YR,Yag,Yda,Ybp;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(YeZ _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1 & L2 & L3).
exact(YjU en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];[apply Jf;unfold YA in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import QchJ QGZ QaIJ QaHq QBf QCH QBQ Qu7 Qr3.
Lemma YdB8 {F}(s:state 64 F)tx log address xs ys count:
(forall ptr,YfM xs ptr ->YfM ys ptr) ->
YrX s log count(Yvx s tx address xs) ->YrX s log count(Yvx s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab & k & v & W & K & V & Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
 
End QbSy.

Module Q6D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QNE.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOZ Qi8 QxC QL3 Qj8.
Import QN2 QMm QNN QOQ Qv2 QQO Qbre QFG QCH QBQ QBf Qr3 Qaq QrK QZ Qep.
Local Opaque Yi guestAst evaluate.
 
Theorem YgUC {F}(e:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbC ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YM3 e tx floor log kbuf address prior(w2n rn) ->
YrX e log(w2n rn)(Yvx e tx address prior) ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yc6X e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
forall w,witer Qj8.journal_guard journal_body e w ->
Yb0i e w tx floor log kbuf address prior rn /\Yc6X w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(YkLw e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx & Ox & Dx);split;[exact(Ye3J x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(Yeyv x y tx log E Ox)|exact(Yiuk x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(Ylw3 e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key
Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(YkTE e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first
M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
 
Theorem YkLv {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbC ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YM3 e tx floor log kbuf address prior(w2n rn) ->
YrX e log(w2n rn)(Yvx e tx address prior) ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yak e bs pl rows n bo arr tx log builder msg fence first ->Yte e tx log ->
YtL e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p) ->
witer Qj8.journal_guard journal_body e w ->
Yrm w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(YgUC e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(YeoB e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,prior,(List.filter(fun r=>bool_decide(Yas r=32))rws).
assert(Cc:w2n count<=YbC)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->Yj w(YgA log i)off=Yj e(YgA log i)off).
{ intros off O;unfold Yj;apply Keep;right;unfold YA;rewrite Yq by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yj in *;rewrite Keep;[exact Gc|left;unfold YA;rewrite Yq by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
 
End Q6D.

Module QR7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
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
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import QOQ Qv2 QQO Q6D Qav.
Local Opaque Yi guestAst evaluate.
Lemma YkLz {F}(u:state 64 F)args b ls rt:code u=Yi ->QJ.entry_call u(strlit "state_restore")args b ls rt ->
b=Yh guestFn_state_restore.
Proof.
intros C(vs & _ & Lk & _).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as <- _ _;reflexivity|discriminate Lk].
Qed.
 


 


Import Qbo.
 
Theorem YkTu {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yrm y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0 & pr0 & L0 & N0 & C0 & D0 & T0 & R & O0).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
apply(YdTq x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yo in *;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End QR7.

Module Q69.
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
Import Qac Qag QJ Qbv Qd1 Qbr QaV.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
 
Lemma Ykfi f args tag key h:tag=strlit "EvmErr" ->
YcC root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
YdX root start P h ->YdX root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(same u z eq_refl Before)end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(same u z eq_refl Before)end.
Qed.
End Handled.
End Q69.

Module QMn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 Qak Qab Qao QN QT QeL QOL Q69 Qh8 Qbv Qd1 Qbe Qag Qac QaV Qbr Qaa QG QQ QJ.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p ||ev_store p.
Definition Ycm2(handler:prog 64->bool)(p:prog 64):bool:=match p with
|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont")
|panLang.Return _=>true
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
YeM handler(YDL finish_allow)h
|_=>base_leaf p end.


Definition return_value(dv:exp 64)(offset:N):bool:=match dv with
|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty")
|Const w=>(offset=?128) &&(w2n w=?0)
|_=>false end.
Definition YaoS(p:prog 64):bool:=match p with
|panLang.Store de dv=>match Yi5 de with Some k=>return_value dv(w2n k)|None=>false end
|_=>false end.
Definition YaRh p:=base_leaf p ||YaoS p.
Example return_finish_checked:YeM(Ycm2 YaRh)(YDL finish_allow)(Yh guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.




Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Lemma YetL handler p:Ycm2 handler p=true ->base_leaf p=true \/
(exists k e,p=Assign Global k e /\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/
exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\tag=strlit "EvmErr" /\f=strlit "create_finish" /\
YeM handler(YDL finish_allow)h=true.
Proof.
intros L;destruct p;cbn[Ycm2]in L;try(left;exact L).
- destruct v;[left;exact L|right;left;lazymatch goal with |-context[Assign Global ?k ?e]=>exists k,e end;split;[reflexivity|]].
apply orb_true_iff in L as[L|L];apply bool_decide_spec in L;[left|right];exact L.
- destruct o as[[[dst|] [[tag[key h]]|]]|];try(left;exact L).
apply andb_true_iff in L as(L & C);apply andb_true_iff in L as(T & Fc);apply bool_decide_spec in T,Fc.
right;right;right;exists tag,key,h,m,l;auto.
Qed.




Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis mapped_start:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->YdX root start P(Assign Global k e).
Hypothesis store:forall de dv,YaoS(panLang.Store de dv)=true ->YdX root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YJ site f args ->YcC root start P site f args.

Local Lemma YgNQ p:base_leaf p=true ->YdX root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(Ydf _(YbP 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.

Local Lemma YiZI p:YaRh p=true ->YdX root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(YgNQ p H)|].
destruct p;cbn[YaoS]in H;try discriminate H;now apply store.
Qed.

Theorem YiKM:YdX root start P(Yh guestFn_finish_child).
Proof.
refine(YfCi root start P transfer(Ycm2 YaRh)_ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(YetL YaRh p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(YgNQ p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply(Ykfi root start P framed);[reflexivity| |].
+ apply calls;[reflexivity|cbn;split;reflexivity].
+ exact(YfCi root start P transfer YaRh YiZI finish_allow calls mapped_start h H).
Qed.
End Effects.
End QMn.

Module QQm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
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
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q69 Qd1 Qbe QeL QOL Qh8 Qdf Qh2 QCx Qbr QaV Qbv Qag Qro QbU Qbo Qad.
 

Definition finish_names := QMn.finish_names.
Definition finish_allow := QMn.finish_allow.
Definition base_leaf := QMn.base_leaf.
Definition ev_store := QMn.ev_store.
Definition handler_leaf := QMn.handler_leaf.








Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma YjvE(x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(YkTu x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->YJ site f args ->YcC root start P site f args.
 
Hypothesis placed:forall de dv(s:state 64 F)dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n Yy ->misses_words y dst(flatten v).






 


End FinishChild.
End QQm.

Module QG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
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
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm QeV Qbv QaV.
Local Opaque Yi guestAst evaluate.
Example restore_quiet:Yeu(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
 


Import Qc5 Qd1 Qbe QeL QOL Qbr Qag QbU QQ.


Definition no_calls(_:funname):=false.




Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
 


Import Qro Qbo Qad.
 












 


Import QgR QGr QAC Qgb QjE Qjt ProtectedGlobal QZ QY.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
 




 






Import Q4s Qaf.


 








 






 
End QG7.

Module Qbnc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qcq1 Qrr QpD QdP QgM QaB Qq9 Qa2.
Local Opaque Yi guestAst evaluate dispatcher.
 


 




Definition Yex5 {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\
aligned 3 stop /\w2n hp<=w2n stop /\w2n stop<=w2n Yy.
 


Import Qaq Qqa QaD Qj8 QaG Qv2 Qbeq QG7 QdL Qbf Qad.
 






 
End Qbnc.

Module Qadw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 QQm Qv2 Qbeq QNA QeV Qc5 Qd1 Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Local Opaque Yi guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Example create_facts:Yeu(strlit "alloc")=true /\Yeu(strlit "memcpy")=true /\
FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
 


 


End Create.






Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
 


Import Qro.
 










 


 






 
End Qadw.

Module Qbpg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn Qbf.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.

Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt QnS.
Import QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QOZ Qi8 QxC QL3.
Import QNi Qcd QeE QazE Qim QEb QNd Qge FirstDirectRows QbSy Qadw Qv2 QagW QKl Qar Qaq QdL QchJ QGZ QaIJ QaHq QBf QCH QBQ Qu7 Qr3 Qie QaG QeV Qc5 Qd1 Qbe QeL Qbv QaV QQ Qj8 QaD Qqa QaI.
Local Opaque Yi guestAst evaluate.
 


 


Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 














 


End Commit.
End Qbpg.

Module QbCO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Local Opaque Yi guestAst evaluate.
 




Import QagW QafN QNA Qar Qcd.
 


Import QbXm Qjo Qx2 QeE QQH Qv2 Qbpg QbSy QaHq Qim QazE.
Example jdel_bs_keeps:forallb(Qah.entry_ok(strlit "bs")Ybtm)(functions guestAst) && Qah.keeps_key(strlit "bs")Ybtm(Yh guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
 
End QbCO.

Module Qblp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL QaA QbC Qb5 Qbn Qbf.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI Qjc QrK.
Import QzN QqH QJl QaL.
Import QJB QDl QFW Qoi QnS.

Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import QagW QafN QNA Qar Qcd.
Import QbXm Qjo Qx2 QeE QQH Qv2 Qbpg QbSy QaHq Qim QazE.
Import QbCO QEb QOB QnD QkQ.
Local Opaque Yi guestAst evaluate.
 
Lemma YffY {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f16 f24 f32 f48 f64,List.In f16 fresh /\List.In f24 fresh /\List.In f32 fresh /\List.In f48 fresh /\List.In f64 fresh /\
Yj s tx 16=Word(Yv f16) /\Yj s tx 24=Word(Yv f24) /\Yj s tx 32=Word(Yv f32) /\
Yj s tx 48=Word(Yv f48) /\Yj s tx 64=Word(Yv f64) /\
List.NoDup[Yv f16;Yv f24;Yv f32;Yv f48;Yv f64].
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YNg _ _ ND)as(ND1 & _);destruct(YNg _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;
inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;
first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
 
Lemma YcEt {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
Yf5 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In off[16;24;32;48;64] ->Yj w tx off=Word(Yv r0) ->Ybb w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(YffY w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & _).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];
[rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If
|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];
injection S as E;rewrite(Ya6 w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
 
Theorem Yjj5 {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yte s tx log ->mapped s ->Yo s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n nj<YbC ->
(exists top z fin,evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\
(forall outer,YaM s hp outer ->Ykv s log(w2n nj)hp outer ->Ykv z log(w2n nj+1)top outer) /\
YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\
code z=Yi /\Ya z(strlit "t")tab /\Ya z(strlit "key")key) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,w2n nj<YbC ->YwP s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy) ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->Yte en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top & z & fin & Ev & Frame & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & Cz & Tz & Kz)QEq DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & Al & Lim & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YaRs s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YJ5 in Ev.
destruct(YaB(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1 & A1 & Rest).
destruct(Yfro z z1 nj Nz A1)as(Fz1 & Lz1 & Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m & Em & Er).
destruct(YbI _ _ z1 m None Em Logic.I)as(vs & p & ls & rt & v & u & Args & Lk & Run2 & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz;rewrite Tz,Kz in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite Cz1,Cz,Yi1g in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in *.
assert(FrEn:Yl en=Yl(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YH<=w2n tx)by exact After.
assert(OHen:Yte en tx log).
{ refine(YdKi s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yl en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(Yiob en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:YwP s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yo en top0 /\aligned 3 top0 /\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yl en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(YbjZ _ _ _ _ Er)as(Mu & Gu & Du & Bu & _).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem YeCw {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
mapped start ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yte s tx log ->Yo s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s ->
(forall(en u:state 64 F)v,w2n nj<YbC ->YwP s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy) ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->Yte en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(Yjj8 root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as[Same|(top & z & fin & Site & Ev & Frame & Ncap & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(Yjj5 Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in *;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import QbXm Qjo Qx2 QeE QQH Qv2 Qbpg QbSy QaHq Qim QazE QagW QafN Qcd.
Lemma w2n_add_small(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
 
End Qblp.

Module QbXn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QagW QafN QKl Qaq QdL Qbf Qcd Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Qb2H.
Import Qblp QOD QNi QNA Qv2 Qar QazE QeE Qmy.
Local Opaque Yi guestAst evaluate.
 
Definition Ycsm {F}(s:state 64 F)(tx:word 64):=forall hp,Yo s hp ->exists r,Yj s tx 24=Word(Yv r) /\YaM s hp r.






 
Theorem marks_keep {F}(s t:state 64 F)tx hp stop:Ycsm s tx ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<dimword 64 ->
(forall a,YA tx 72 a ->memory t a=memory s a) ->
(forall r b len a,Yj s tx 24=Word(Yv r) ->YaM s hp r ->YV r b len ->YA b len a ->memory t a=memory s a) ->
Ycsm t tx.
Proof.
intros Mr H Pt Le D B Fit Ktx Kr hq Hq.
pose proof(Yc7 t stop hq Pt Hq)as Eq;subst hq.
destruct(Mr hp H)as(r & S & Tr);exists r;split.
- unfold Yj in *;rewrite Ktx;[exact S|].
unfold YA;rewrite(w2n_add_small tx 24 ltac:(lia));lia.
- apply(YVi t hp stop r);[|exact Le].
apply(Yed s t hp r Tr D B);intros b len cell Sg C;exact(Kr r b len cell S Tr Sg C).
Qed.
 


 


 
End QbXn.

Module QmD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QagW QafN QKl Qaq QdL Qbf Qcd Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Qb2H.
Import Qblp QOD QNi QNA Qv2 Qar QazE QeE Qmy.
Import QbXn.
Local Opaque Yi guestAst evaluate.
 
Definition Yjr {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,Yo s hp ->exists r,Yj s base off=Word(Yv r) /\YaM s hp r.
Definition YeFL {F}(s:state 64 F)(bs tx msg:word 64):=Yjr s bs 72 /\Yjr s tx 24 /\Yjr s msg 152 /\Yjr s msg 160.


Lemma YhPy {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yj s bs 72=Word(Yv r0) ->Ybb s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Gr & _).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;
inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;
inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(Yj s bs 72=Word(Yv y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(Ya6 s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma YgqA {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->
Yj s msg off=Word(Yv r0) ->Ybb s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & Gr & _).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(Yj s msg 152=Word(Yv y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(Ya6 s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(Yj s msg 160=Word(Yv y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(Ya6 s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
 
Definition Ygjb(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma YdD4 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(Ygjb bs tx msg) ->
Yj s base off=Word(Yv r0) ->Ybb s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[Ygjb List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <- <-.
- exact(YhPy s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(YcEt s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(YgqA s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(YgqA s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.


 
Theorem Ygja {F}(s t:state 64 F)base off len hp stop:Yjr s base off ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 ->
(forall a,YA base len a ->memory t a=memory s a) ->
(forall r b l a,Yj s base off=Word(Yv r) ->YaM s hp r ->YV r b l ->YA b l a ->memory t a=memory s a) ->
Yjr t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(Yc7 t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r & S & Tr);exists r;split.
- unfold Yj in *;rewrite Kb;[exact S|].
unfold YA;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(YVi t hp stop r);[|exact Le].
apply(Yed s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
 


 
End QmD.

Module Q8I.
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
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Import Q7u QadP Qajb.
Open Scope N_scope.
Import Qad QakD QCt Qco QbI QcD QaI QZ Qbo.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
 
Theorem Ylua input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper tx log buf address fence first ak hpP,
reached body sys Ybe wrapper /\reached Ybe wrapper Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\lower<=clock mid /\
Ya process(strlit "msg")msg /\Yg4 process msg te /\
YaV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YLk process tx log address /\
Yaj process msg 152 first /\Yaj process msg 160 ak /\
Yd5 process first /\Yd5 process ak /\
Yo process hpP /\w2n msg+176<=w2n first /\w2n first+88<=w2n ak /\w2n ak+88<=w2n hpP.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Ye13 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & Fields) & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(Y6O input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(Yage input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YdJo wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(Yzl call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(Y3n wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YBJ wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YNe wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(YYP wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yaj process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in *;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:Yg4 process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in *;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
destruct(Yada input ctxt s0 k call msg lower D Full U P Time Msg)as(tab & ak & stop & S152 & S160 & WBase & WLow & WGap & Old & New).
assert(Etab:tab=first).
{ destruct S152 as(_ & C1);destruct First as(_ & C2);rewrite C1 in C2;injection C2 as E0;exact E0. }
subst tab.
destruct Old as(ks & ns & ord & half & _ & _ & EmptyAa & _).
destruct New as(Hstop & _ & (AkLo & AkHi) & (ks2 & ns2 & ord2 & half2 & _ & _ & EmptyAk & _)).
destruct Prefix as[Hb Ha _ Sp _ _ Dom _ Keep].
assert(Ep:packet=stop).
{ change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Hb.
unfold Yo in Hstop;rewrite Hb in Hstop;injection Hstop as E0;exact E0. }
subst stop.
assert(Cell:forall off,off+8<=176 ->Yj process msg off=Yj call msg off).
{ intros off Lo0;unfold Yj;rewrite Keep;[reflexivity|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(Root:forall t,w2n t+88<=w2n packet ->Yd5 call t ->Yd5 process t).
{ intros t Fit0 E0;unfold Yd5,Yj in *;rewrite Keep;[exact E0|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
exists process,mid,frame,msg,te,wrapper,tx,log,buf,address,fence,first,ak,top.
split;[exact E|split;[exact Process|split;[exact Body|split;[|split;[exact Name|split;[exact Empty|split;[exact Pg|split;[exact W|split;[exact Preserved|]]]]]]]]].
- pose proof(YaN _ _ _ _ Process)as T0;rewrite R,Body in T0;cbn[snd]in T0.
rewrite system_tail_shape in Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
rewrite evaluate_eqn in Skip;injection Skip as <-.
pose proof(evaluate_clock _ _ _ _ Tail)as L0;change(clock last<=clock returned)in L0;lia.
- split;[exact FirstAtProcess|split;[split;[rewrite Dom;exact(proj1 S160)|unfold Yj in *;rewrite(Cell 160 ltac:(lia));exact(proj2 S160)]|]].
split;[exact(Root first ltac:(lia)EmptyAa)|split;[exact(Root ak ltac:(lia)EmptyAk)|]].
split;[exact Ha|split;[exact WLow|split;[exact WGap|lia]]].
Qed.
Import Qake Qft QaA.
 


Import Qae QdH Qa3 QaJ QaQ QhL Qcl Qit QhJ QaL Qak QbU QaB Qaff Qag Qav QJ Qaa QcQ QbD QaF.
Example child_tail_shapes:Yax=Seq panLang.Skip(Seq preparation prepared) /\
prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq Ytn Ycq)) /\
FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
 
Theorem Ydm5 {F}(after t:state 64 F)ret rec:
code after=Yi ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Yax,after)=(Some(panSem.Return ret),t) ->
(exists r u,evaluate(preparation,after)=(Some r,u)) \/
exists t1 launch last,evaluate(preparation,after)=(None,t1) /\
reached Yax after Ycq launch /\evaluate(Ycq,launch)=(Some(panSem.Return ret),last) /\
(forall a,a<>(rec+n2w 24)%w ->memory launch a=memory t1 a) /\globals launch=globals t1 /\memaddrs launch=memaddrs t1 /\be launch=be t1.
Proof.
intros C Cur Run.
destruct child_tail_shapes as(Sh1 & Sh2 & Fsnap).
pose proof(eq_rect _(fun q=>reached Yax after q after)(reached_root Yax after)_ Sh1)as R0.
rewrite Sh1 in Run.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Run)as(a0 & Skip0 & Run1).
pose proof(reached_child _ _ _ _ _ _ R0(seq_right_run _ _ _ _ Skip0))as R1.
rewrite evaluate_eqn in Skip0;injection Skip0 as <-.
rewrite evaluate_eqn in Run1;cbn[evaluate_body]in Run1;rewrite fix_clock_evaluate in Run1.
destruct(evaluate(preparation,after))as[[r|]t1]eqn:Prep;[left;exists r,t1;reflexivity|right].
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Prep))as R2.
assert(Ct1:code t1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Prep)C).
assert(Cur1:FLOOKUP(globals t1)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(YOm after t1 C Prep _(or_intror eq_refl));exact Cur).
rewrite Sh2 in Run1;pose proof(eq_rect _(fun q=>reached Yax after q t1)R2 _ Sh2)as R2'.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Run1)as(a1 & Skip1 & Run2).
pose proof(reached_child _ _ _ _ _ _ R2'(seq_right_run _ _ _ _ Skip1))as R3.
rewrite evaluate_eqn in Skip1;injection Skip1 as <-.
destruct(Y8W _ _ _ _ _ t1 t ret Run2)as(b & ls & rt & v & mid & last & En & G & Edge & Tail & Et).
pose proof(reached_child _ _ _ _ _ _ R3(YwQ _ _ _ _ Edge))as R4.
destruct En as(vs & Args & L & _).
pose proof(Yox _ _ _ _ t1 t ret vs b ls rt v mid Run2 Args L G)as Shp.
destruct(Ye4 v Shp)as(w0 & Ev0).
unfold lookup_code in L;rewrite Ct1,Fsnap in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals(FEMPTY |++ [])(dec_clock t1))mid _ Ct1 G)as Dm.
destruct(evaluate_invariants _ _ _ _ G)as(Dd & _ & Bb & _).
lazymatch type of Tail with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Gn1:globals n1=globals t1)by exact(f_equal snd Dm).
assert(Mn1:memory n1=memory t1)by exact(f_equal fst Dm).
pose proof(fun Hf=>YaB _ _ n1 last ret Hf Tail)as RS;destruct(RS eq_refl)as(launch & St & Rest).
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ St))as R5.
assert(Ea:eval n1(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gn1;exact Cur1).
assert(Ew:eval n1(Var Local(strlit "snapshot"))=Some(ValWord w0)).
{ unfold n1;cbn[eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[rewrite Ev0;reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(YbE _ _ _ _ _ _ Ea Ew St)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ St)as(_ & Gs).
destruct(evaluate_invariants _ _ _ _ St)as(Ds & _ & Bs & _).
exists t1,launch,last;split;[reflexivity|split;[exact R5|split;[exact Rest|split;[|split;[|split]]]]].
- intros a Na;rewrite(Keep a Na),Mn1;reflexivity.
- rewrite Gs;exact Gn1.
- rewrite Ds;exact Dd.
- rewrite Bs;exact Bb.
Qed.

 
End Q8I.

Module Qadg.
Import Qh6 Qbm QbT QY Qds QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qgr Qfv QbW QcP Qar Qaq QaG Qa9 QaA Qa4 QBA Qc9 QfJ.
Local Opaque Yi guestAst evaluate.
 
Definition YQ8 {F}(s t:state 64 F)(r:table_instance):=forall b len x,YV r b len ->YA b len x ->memory t x=memory s x.
Lemma YaJI {F}(s:state 64 F)hp r:Yay s hp r ->YAQ s(Yv r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_ & _ & _ & Min & _ & _ & _ & _ & Shape).
assert(LH:exists pos next,YdP s tab ks ns ord pos size(8*lanes)(2*half) /\Ydj s tab(n2w 0)next(2*half)(8*lanes)).
{ destruct Shape as[(Lay & Head & _)|(pos & next & ((Lay & Head) & _) & _)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Head). }
destruct LH as(pos & next & Lay & Head).
destruct Lay as((HR & NR & OR) & KL & KN & P & W & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YAQ,YMC;cbn[Yv];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yy)with 2952790016 in OR.
assert(Bounds:size<dimword 64 /\8*lanes<dimword 64 /\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma Yc4l {F}(s:state 64 F)hp h q r:Yay s hp q ->Ybb s h r ->Yv q=Yv r ->q=r.
Proof. intros A B E;rewrite<-(YaJI s hp q A),<-(Yqh s h r B);now rewrite E. Qed.
 
Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\Yj s msg off=Word(Yv r).
 



 
Lemma Yaiz(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small k)by lia;apply N.mod_small;exact H. Qed.
Lemma nodup_app_apart {A}(l1 l2:list A)a:List.NoDup(l1++l2) ->List.In a l1 ->List.In a l2 ->False.
Proof.
induction l1 as[|x l IH];cbn;[tauto|].
intros N I J;apply NoDup_cons_iff in N as[Nx Nl];destruct I as[<-|I];[apply Nx;apply in_or_app;right;exact J|exact(IH Nl I J)].
Qed.
Definition tracked {F}(s:state 64 F)msg r:=warm_member s msg r /\YAQ s(Yv r)=r /\
w2n(Yv r)+88<=w2n(array_keys(table_arrays_at r)).
Lemma YfeK {F}(s:state 64 F)msg hp owns L warm r:
List.Forall2(YaP s msg)message_access_rows warm ->YdC s hp owns L ->(forall q,List.In q warm ->List.In q L) ->
tracked s msg r ->List.In r warm.
Proof.
intros Warm Group Sub((off & Off & Wslot) & Rd & _).
assert(Wm:exists q,List.In q warm /\Yv q=Yv r).
{ unfold message_access_rows in Warm.
inversion Warm as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
destruct Off as[->| ->].
- exists y0;split;[cbn;tauto|].
pose proof(proj2(proj1 R0))as S0;change(Yj s msg 152=Word(Yv y0))in S0;rewrite S0 in Wslot;injection Wslot as E0;exact E0.
- exists y1;split;[cbn;tauto|].
pose proof(proj2(proj1 R1))as S1;change(Yj s msg 160=Word(Yv y1))in S1;rewrite S1 in Wslot;injection Wslot as E0;exact E0. }
destruct Wm as(q & Iq & Eq).
pose proof(YaJI s hp q(proj1(proj1 Group q(Sub q Iq))))as Rq.
rewrite Eq,Rd in Rq;rewrite Rq;exact Iq.
Qed.
Lemma Ylz8 {F}(s t:state 64 F)msg r:
tracked s msg r ->YQ8 s t r ->(forall off,off=152 \/off=160 ->Yj t msg off=Yj s msg off) ->tracked t msg r.
Proof.
intros((off & Off & W) & Rd & Lo)Kept Msg.
split;[exists off;split;[exact Off|rewrite(Msg off Off);exact W]|split;[|exact Lo]].
assert(Cell:forall o,o+8<=88 ->Yj t(Yv r)o=Yj s(Yv r)o).
{ intros o Ho;unfold Yj;apply(Kept(Yv r)88);[unfold YV,YJE,Ytq;left;split;reflexivity|].
pose proof(w2n_lt(array_keys(table_arrays_at r))).
unfold YA;rewrite Yaiz by lia;lia. }
rewrite<-Rd at 2;unfold YAQ,YMC;rewrite !Cell by lia;reflexivity.
Qed.
 
Theorem YgPh {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret r:
YaR s bs tx msg fence first owns ->List.In row(owner_rows o) ->o<>warm_fields ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
tracked s msg r ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YQ8 s t r.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member NotWarm Slot M T K V Fit Query Tr Run.
pose proof(YfeK s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\List.In item(old++fresh) /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |exfalso;exact(NotWarm eq_refl)].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|split;[apply in_or_app;left;apply in_or_app;right;left;reflexivity|exact Binding]].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|split;[apply in_or_app;right;apply in_or_app;right;left;reflexivity|exact Binding]]. }
destruct Sel as(pre & item & post & ListEq & Iitem & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Nw:Yv r<>Yv item).
{ intros E;rewrite map_app in Unique;apply(nodup_app_apart _ _(Yv r)Unique);[rewrite E;apply in_map;exact Iitem|apply in_map;exact Iw]. }
assert(IqG:List.In r(pre++item::post))by(rewrite<-ListEq;apply in_or_app;right;exact Iw).
rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
destruct(Yapa s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(Ir:List.In r(pre++post)).
{ apply in_app_or in IqG as[I|[E0|I]];[apply in_or_app;left;exact I|exfalso;apply Nw;rewrite E0;reflexivity|apply in_or_app;right;exact I]. }
intros b len x Sg C;apply(Keep b len x);[right;exists r;exact(conj Ir Sg)|exact C].
Qed.
End Qadg.

Module Qakf.
Import Qas.
Import Qbn Q9b QaA Qaq.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT.
Import alignment.
Import Qb5 Qfv.
Import QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qcu QcA Qdw QfN QfW Qcs Qcp Qjk.
Import QgJ.

Import QeQ Qe2.
Import QfJ Qf4 QfL Qhg Qc9 QiA Qzl.
Import Qds QcD QfT QaF QpO Qpn QkX Qfu.
Import Qbs Qfw Qtc.
Import Qtl.
Import Qf0 Qir Qx0 Qdy.
Import Qbd QWI QKr Qbe Qdl Qui QcQ QbD Qgh.
Import QLH QjW.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import Q4A.
Import Qa6.
Import QEH.
Import QM5.
Import QDX Qrx Qip.
Import QLe QabI QiN QfU.
Import QAY.
Import QUR QzA QKg Qwx QBs Qxw.
Import QPB Q3A Q1N.
Import QA0 Qage.

Import Qas8.
Import QbW Qar QcP Qgr QdV QlY Qbx Qbm Qf8 Qbc.
Import Qadg.

 
Lemma YlAf {F}(s t:state 64 F)msg r:memory t=memory s ->tracked s msg r ->tracked t msg r.
Proof. intros E;unfold tracked,warm_member,YAQ,YMC,Yj;rewrite E;exact(fun T=>T). Qed.
Lemma YcRY {F}(s:state 64 F)bs tx msg fence first owns r:
YaR s bs tx msg fence first owns ->tracked s msg r ->
exists hp,Yo s hp /\Yay s hp r /\Yat owns r.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Tr.
pose proof(YfeK s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
exists hp;split;[exact H|exact(proj1 Group r(in_or_app _ _ _(or_intror Iw)))].
Qed.
Lemma Yk4S {F}(s t:state 64 F)bs tx msg fence first owns r b0 len0:
YaR s bs tx msg fence first owns ->tracked s msg r ->owns b0 len0 ->
(forall a,w2n a+8<=w2n b0 \/w2n b0+len0<=w2n a ->memory t a=memory s a) ->YQ8 s t r.
Proof.
intros G Tr O Out;destruct(YcRY s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;apply Out;destruct(Ap b0 len0 b len O Sg)as[L|L];unfold YA in C;[right|left];lia.
Qed.
Lemma Yk4T {F}(s t:state 64 F)bs tx msg fence first owns r:
YaR s bs tx msg fence first owns ->tracked s msg r ->owns(n2w 88)(w2n bs+80-88) ->
(forall hp,Yo s hp ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->YQ8 s t r.
Proof.
intros G Tr O Low;destruct(YcRY s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(Yc1 s hp r b len Rd Sg)as(Lo & Hi).
pose proof(proj1 Rd)as Base;unfold sourceBase in Base.
unfold YA in C;apply(Low hp H);destruct(Ap _ _ b len O Sg)as[L|L];change(w2n(n2w 88:word 64))with 88 in L;lia.
Qed.
Lemma YbRL {F}(s t:state 64 F)msg r:
tracked s msg r ->YQ8 s t r ->w2n msg+176<=dimword 64 ->(forall a,YA msg 176 a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros Tr K Fit Msg;apply(Ylz8 s t msg r Tr K);intros off Off;destruct Off as[->| ->];unfold Yj;apply Msg;
unfold YA;rewrite Yaiz by lia;lia.
Qed.
Lemma Yakt {F}(s:state 64 F)bs tx msg fence first owns:
YaR s bs tx msg fence first owns ->w2n msg+176<=dimword 64 /\w2n tx+72<=w2n msg.
Proof. intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & _);pose proof(w2n_lt first);lia. Qed.

Lemma Yb3r {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row key name r:
mapped s ->YaR s bs tx msg fence first owns ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
tracked s msg r ->evaluate(YdR(record_offset row)name,s)=(None,t) ->YQ8 s t r.
Proof.
intros M G Member Key Fit Query Tr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaR en bs tx msg fence first owns)
by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(YgPh en fin bs tx msg fence first owns transaction_fields row(Yv item)key(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma YedH {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)addr ret r:
mapped s ->YaR s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,Yct addr 20 a ->exists b len,owns b len /\YA b len a) ->Ya s(strlit "addr")addr ->
tracked s msg r ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YQ8 s t r.
Proof.
intros M G Fit Query Addr Tr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:YaR en bs tx msg fence first owns)
by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(YgPh en fin bs tx msg fence first owns block_fields row(Yv item)addr(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yh5e {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:
mapped s ->YaR s bs tx msg fence first owns ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->tracked s msg r ->evaluate(YdR 40 "k",s)=(None,t) ->YQ8 s t r.
Proof.
intros M G addr Fit Key Tr Run;set(row:=Build_record_table 40 52 56 8).
refine(Yb3r s t bs tx msg fence first owns row addr "k" r M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Tr Run).
intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
Theorem YeiD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret r:
let buf:=YE bs in mapped s ->YaR s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
tracked s msg r ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YQ8 s t r.
Proof.
intros buf M G Buf Lo Floor Tr Run.
pose proof(Yakt s bs tx msg fence first owns G)as(MsgFit & MsgAbove).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- intros b len x _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Ya6W s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(f_equal fst Before:memory en=memory s)as MemEn.
pose proof(YlAf s en msg r MemEn Tr)as Te.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz & Around);
pose proof(YdKd entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;
assert(Kz:YQ8 entry z r)by(apply(Yk4S entry z bs tx msg fence first owns r buf 64 Ge0 Te ltac:(apply Cover;left;apply active_key_region));
intros a Hor;apply Around;destruct Hor;[left|right];lia);
assert(Tz:tracked z msg r)by(apply(YbRL entry z msg r Te Kz MsgFit);intros a C;apply Around;right;unfold YA in C;lia)
end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
assert(Tu:tracked u msg r)by exact Tz.
pose proof(Yh5e u mid bs pl rows n bo arr tx log builder msg fence first owns Cover r Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Tu Write)as Km.
pose proof(YP _ _ _ _ Write Mu)as Mm.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem.
intros b0 len x Sg C;rewrite Mem,(Km b0 len x Sg C);change(memory z x=memory s x);rewrite(Kz b0 len x Sg C);exact(f_equal(fun m=>m x)MemEn).
Qed.
Lemma YlQm input ctxt s0 k sys en last lower bs tx msg fence first(owns:word 64->N->Prop)rv h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaR en bs tx msg fence first owns ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yo en h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory last x=memory en x.
Proof.
intros D start Sys Site U P G Floor Run Time Hh x L Hx;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
unfold Yo in Hh,Hp;rewrite Hh in Hp;injection Hp as <-.
destruct(Yac9 input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last h nib x lower rv D At Hh Hi Hx Nib);try assumption;lia.
Qed.
Theorem YfjR input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaR en bs tx msg fence first owns ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
tracked en msg r ->YQ8 en last r.
Proof.
intros D start Sys Site U P G Floor Run Time Tr.
apply(Yk4T en last bs tx msg fence first owns r G Tr);[apply Cover;left;left;unfold Ybp;right;right;right;right;right;auto|].
intros h Hh;exact(YlQm input ctxt s0 k sys en last lower bs tx msg fence first owns rv h D Sys Site U P G Floor Run Time Hh).
Qed.
Lemma Ye5F {F}(s t:state 64 F)bs tx msg fence first owns r:
YaR s bs tx msg fence first owns ->tracked s msg r ->
(forall hp,Yo s hp ->forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YQ8 s t r.
Proof.
intros G Tr Low;destruct(YcRY s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(Yc1 s hp r b len Rd Sg)as(Lo & Hi).
unfold YA in C;apply(Low hp H);lia.
Qed.
Lemma YbAe {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)r:
YaR s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
tracked s msg r ->YQ8 s t r ->(forall a,YGr owns a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros G Reg Tr K W;apply(YbRL s t msg r Tr K(proj1(Yakt s bs tx msg fence first owns G)));intros a C.
apply W;exact(proj1(message_external_region s bs tx msg fence first owns a G Reg(or_introl C))).
Qed.
Theorem YhLG input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaR st bs tx msg fence first owns ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
tracked st msg r ->YQ8 st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YoL _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- intros b len x _ _;change(memory(Yl last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaR en bs tx msg fence first owns)by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(YedH en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(YbhU en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
pose proof(YbAe en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaR before bs tx msg fence first owns)by(change(YaR(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yl before)msg r);rewrite Next;exact Tf).
pose proof(Yn _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaN _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YfjR input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.
Theorem YfV9 input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaR ex bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
tracked ex msg r ->YQ8 ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:YaR mark bs tx msg fence first owns)by(change(YaR(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yl mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yb3r mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Y8q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga & Wa).
pose proof(YbAe mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ykd dispatch msg a \/YX7 start bs a).
assert(Obs:forall a,protected a ->YGr owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YQu _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+ apply Cover;left;left;unfold Ybp;right;right;right;right;right;auto.
+ unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yasc _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaR result bs tx msg fence first owns /\(forall a,protected a ->memory result a=memory after a) /\YQ8 after result r).
{ destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|split;[intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yl result)x=memory after x);now rewrite Hit]].
change(YaR(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaR m bs tx msg fence first owns)by(change(YaR(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yl m)msg r);rewrite Fm;exact Ta).
pose proof(Yb3r m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Y8q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3 & Wz).
pose proof(YbAe m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact A).
pose proof(YhLG input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(Yeo5 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(YaR(Yl result)bs tx msg fence first owns);rewrite Final;exact End|split].
+ intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm.
+ intros b len x Sg C;change(memory(Yl result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yl m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr & Wr & K5).
assert(Tr5:tracked result msg r).
{ apply(YbRL after result msg r Ta K5(proj1(Yakt _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
assert(K6:YQ8 result lookup r).
{ apply(Ye5F result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as <-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(YbRL result lookup msg r Tr5 K6(proj1(Yakt _ _ _ _ _ _ _ Gr)));intros a C;unfold YA in C;exact(Old a ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:YaR lookup bs tx msg fence first owns).
{ apply(YGD result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YeiD lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yl ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yl mark)x=memory ex x);now rewrite Entry.
Qed.
End Qakf.

Module QXX.
Import Base.
Import words alignment.
Import panSem.
Import QbT QaqM Qzl Qapo Qli Qh6 QHK Qaq Qar Qa4 Qfp.

Open Scope N_scope.

Theorem YazE hp row key lanes:
aligned 3 key ->Yas row<=8*lanes ->w2n key+8*lanes<=w2n hp ->
Yat(fun b len=>b=key /\len=8*lanes)row ->
let a:=table_arrays_at row in
Yoi(Yv row)hp(array_keys a)(array_nodes a)(array_order a)
(YcT a)(table_stride row)key(Yas row).
Proof.
intros Align Size Bound Apart.
assert(Width:w2n key+Yas row<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply aligned_iff in Align;change(w2n key mod 8=0)in Align.
assert(Packet:forall a,Yct key(Yas row)a ->w2n key<=w2n a /\w2n a+8<=w2n key+8*lanes).
{ intros a(j & J & ->);rewrite(Ynn key(Yas row)j Width J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate))as KeyDiv.
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate))as SumDiv.
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate))as Rest.
lia. }
assert(Away:forall b len a,YV row b len ->Yct key(Yas row)a ->Yu4 a b len).
{ intros b len a Seg Contains.
pose proof(Packet a Contains)as(Low & High).
pose proof(Apart key(8*lanes)b len(conj eq_refl eq_refl)Seg)as Sep.
unfold YS in Sep;unfold Yu4;lia. }
split.
- intros a WordAt;split;[pose proof(Packet a WordAt);lia|].
exact(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt).
- split;[lia|].
split.
+ pose proof(Apart key(8*lanes) (array_keys(table_arrays_at row))
((YcT(table_arrays_at row)+1)*table_stride row)
(conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))as Sep.
unfold YS in Sep;lia.
+ intros a WordAt.
exact(conj(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt)
(conj(Away _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))WordAt)
(conj(Away _ _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))WordAt)
(Away _ _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))WordAt)))).
Qed.
End QXX.

Module QEc.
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
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Local Opaque Yi guestAst evaluate.
Example warm_address_facts:
Yh guestFn_warm_address=Seq(panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]);Var Local(strlit "addr");Const(n2w 1)])(panLang.Return(Const(n2w 0))) /\
FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma YbJr {F}(x:state 64 F)g base off tab:FLOOKUP(globals x)g=Some(ValWord base) ->
eval x(panLang.Load One(Op asm.Add[Var Global g;Const(n2w off)]))=Some(ValWord tab) ->Yj x base off=Word tab.
Proof.
intros G E;cbn[eval extra.OPT_MMAP lookup_kvar]in E;rewrite G in E;cbn in E.
destruct(classical_dec _);[|discriminate E];injection E as E;rewrite word_add_n2w,N.add_0_r in E;exact E.
Qed.
 
Theorem YfhL {F}(s t:state 64 F)child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yv r) ->
Ya s(strlit "addr")a ->YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yas r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yat(fun b len=>b=a /\len=24)r ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop r',Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv r'=Yv r /\Yas r'=Yas r /\table_stride r'=table_stride r /\YaM t stop r' /\
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yat(fun c k=>c=base /\k=bytes)r ->
YA base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaB _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(Ydi s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(Ydi s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=Yv r).
{ pose proof(YbJr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaM e2 hp r)by exact(Yhs s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yo e2 hp)by exact H.
pose proof(YazE hp r a 3 Aa ltac:(lia)Ka Ap)as RQ;cbv zeta in RQ.
destruct(Ygx4 e2 z r hp a vw v Tr2 H2 Al Lim RQ Me2 Ht Hk Hv Body)as(stop & r' & Pt & At' & Span & Ea & Eb & Es & Tr' & ApT).
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists stop,r';split;[unfold Yo;rewrite Gt;exact Pt|split;[exact At'|split;[exact Span|split;[exact Ea|split;[exact Eb|split;[exact Es|]]]]]].
split;[apply(Yhs z t stop r');[exact Mt|rewrite Dmt,Dz;reflexivity|rewrite Bmt,Bz;reflexivity|exact Tr']|].
split;[exact ApT|split;[|split;[exact Dmt|exact Bmt]]].
intros base bytes cell B1 B2 B3 ApX C.
rewrite Mt.
exact(YjU e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body base bytes cell B1 B2 B3
(proj1(YeZ _ _)ApX base bytes(conj eq_refl eq_refl))C).
Qed.
Example warm_address_lookup:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YlJe {F}(x y:state 64 F)(arg:exp 64)child r hp a:
mapped x ->eval x arg=Some(ValWord a) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yj x child 168=Word(Yv r) ->
YaM x hp r ->Yo x hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yas r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yat(fun b len=>b=a /\len=24)r ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',Yo y stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv r'=Yv r /\Yas r'=Yas r /\table_stride r'=table_stride r /\YaM y stop r' /\
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yat(fun c k=>c=base /\k=bytes)r ->
YA base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x /\be y=be x /\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr H Al Lim Bytes Aa Ka Ap Call.
destruct(call_none _ _ x y Call)as(b & ls & rt & v & z & En & Body & ->).
destruct(Ydi x(strlit "warm_address")_ b ls rt _ _ _ 0%nat(strlit "addr")arg(proj1 M)En warm_address_lookup eq_refl eq_refl)
as(a' & -> & Ea' & Ha).
rewrite Ea in Ea';injection Ea' as <-.
set(e:=set_locals ls(dec_clock x))in *.
destruct(YfhL e z child r hp a v M Ev Slot Ha(Yhs x e hp r eq_refl eq_refl eq_refl Tr)H Al Lim Bytes Aa Ka Ap Body)
as(stop & r' & Pt & At & Span & E1 & E2 & E3 & Tr' & ApT & Keep & Dm & Bm).
exists stop,r';split;[exact Pt|split;[exact At|split;[exact Span|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
split;[exact(Yhs z(set_locals(locals x)z)stop r' eq_refl eq_refl eq_refl Tr')|].
split;[exact ApT|split;[exact Keep|split;[exact Dm|split;[exact Bm|reflexivity]]]].
Qed.
Import Qim Qjc QeE.
 
Lemma Yevn {F}(s:state 64 F)h0 r a:YaM s h0 r ->w2n h0<=w2n a ->Yat(fun b len=>b=a /\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(Yil s h0 r c k Tr Sg);unfold YS;lia. Qed.
 
Theorem YioP {F}(x y:state 64 F)(arg:exp 64)child r h0 h1:
mapped x ->eval x arg=Some(ValWord h0) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yj x child 168=Word(Yv r) ->
YaM x h0 r ->aligned 3 h0 ->Yo x h1 ->aligned 3 h1 ->w2n h0+24<=w2n h1 ->w2n h1<=w2n Yy ->Yas r<=24 ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',Yo y stop /\aligned 3 stop /\w2n h1<=w2n stop<=w2n Yy /\
Yv r'=Yv r /\Yas r'=Yas r /\table_stride r'=table_stride r /\YaM y stop r' /\
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n h1) ->Yat X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n h1 ->Yat(fun c k=>c=base /\k=bytes)r ->
YA base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x /\be y=be x /\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr A0 H A1 Fit Lim Bytes Call.
exact(YlJe x y arg child r h1 h0 M Ea Ev Slot(YpT x h0 h1 r ltac:(lia)Tr)H A1 Lim Bytes A0 Fit
(Yevn x h0 r h0 Tr(N.le_refl _))Call).
Qed.
 
End QEc.

Module Qbnd.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qcu QcA Qdw QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr QaA3 Qawj.
Import QfU QFs Qbq Qkj Qayj Q4B QawZ QaEW QaoK Qb1 Qap Qjn QYN QKy.
Import QlA QjZ QYs QaL Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT Qi5 QZb.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QbU QaE QZ0 Qcl Q4i Qiy Qm3 Qa1 QdW Qfc QdH QbK Qqv.
Import QTv Q4U.
Import QT8 QQk Qsi.
Import QUP.
Import QUX Q0v Qfe.
Import asm.
Import Qaau QbD QcZ.
Import QaX QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QsF QaY QnG Qbc Qdl.
Import Qabx QcD QhY Qbe.
Import QeQ QpO QkX Qhz.
Import Q7j.
Import QaTG.
Import Qbc4.
Import ffi.
Import Qun QBa QbV QfD QvX.
Import Qeq Qrd QwK Qca QaK Qek Qbp Qay QaC.
Import QH6 QiV.
Import QcW Qs4.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd.
Import Qa2 Qdu QHd QGL QgS.
Import QfF Qel Qjp.
Import Qcc QHG Qmo QbF.
Import QJ5 QAA QwQ QeO.
Import Qs9 Qq1.
Import QcR QrV Qeh Qbl.
Import Qce Qbw Qbv QaV.
Import QcY Qv5 QDt Qok.
Import QkO QhG QKw.
Import Qmn QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qcv Qagd Qbr QaF QaJ.
Import QND Q8m Qjb QaP.
Import QacA.
Import QXc QRT.
Import QnH.
Import Qy7.
Import QHM QHN.
Import QO2 Qt4 Qxf QiM.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz.
Import Qaop.
Import QaMH QiN QaA1.
Import QaFe.

Import QbN.
Import QaHn QMu Q7R.
Import Qast QacV Qajz Qj6 Qag6.
Import QVo QPB.
Import QAY.
Import QaMg Q57 QCy Q9N Qm7.
Import Qcd QeE Qjc Qim QbW Qbx Qc9.
Import QfC Qf1 Qcm QaS QbC QEc.
Import Qadg Qakf.

 
Import QbSr.
Lemma YffN {F}(s:state 64 F)h r msg off:(off=152 \/off=160) ->YaM s h r ->Yj s msg off=Word(Yv r) ->tracked s msg r.
Proof.
intros Off Tr W;split;[exists off;exact(conj Off W)|split;[exact(Yqh s h r(proj1 Tr))|]].
destruct r as[tab size lanes[ks ns ord half]];destruct Tr as((_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _)) & _).
cbn[Yv table_arrays_at array_keys];exact(proj1(proj2 Lay)).
Qed.

Lemma YhtW {F}(s:state 64 F)msg items rest aa ak:
List.Forall2(YaP s msg)message_access_rows items ->
List.NoDup(map Yv(rest++items)) ->
Yj s msg 152=Word aa ->Yj s msg 160=Word ak ->ak<>aa.
Proof.
intros Rows ND A K;unfold message_access_rows in Rows.
inversion Rows as[|a x l xs R0 R1];subst;inversion R1 as[|b y m ys R2 R3];subst;inversion R3;subst.
pose proof(proj2(proj1 R0))as X;pose proof(proj2(proj1 R2))as Y.
change(Yj s msg 152=Word(Yv x))in X;change(Yj s msg 160=Word(Yv y))in Y.
rewrite X in A;rewrite Y in K;injection A as <-;injection K as <-.
rewrite map_app in ND;idtac.
assert(N:List.NoDup(map Yv[x;y])).
{ clear - ND;induction(map Yv rest);[exact ND|inversion ND;auto]. }
inversion N as[|v vs Apart _];subst;cbn in Apart;tauto.
Qed.
Theorem YlKt {F}(s t:state 64 F)child tab key bs tx msg fence first owns h r:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->YaR s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(delegated_warm,s)=(None,t) ->YaM s h r ->Yj s msg 160=Word(Yv r) ->
YaM t h r /\Yj t msg 160=Word(Yv r) /\YaR t bs tx msg fence first owns.
Proof.
intros M K Ev Frame AA G Bs Tx Reg Fit Query Run Tr AK.
destruct(YcdA s t child tab key bs tx msg fence first owns M K Ev Frame AA G Run)
as(hp & old & fresh & warm & H & Block & Fresh & Warm & Gr & ND & Peer).
assert(Sub:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
pose proof(YffN s h r msg 160(or_intror eq_refl)Tr AK)as Track.
pose proof(YfeK s msg hp owns _ warm r Warm Gr Sub Track)as In.
pose proof(YhtW s msg warm(old++fresh)tab(Yv r)Warm ND AA AK)as Ne.
destruct(YbSm s t child tab key bs tx msg fence first owns M K Ev Frame AA G Bs Tx Reg Fit Query Run)
as(_ & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(Yed s t h r Tr Dom Byte(fun b len a=>Peer r b len a(Sub r In)Ne))|split;[|exact Gt]].
pose proof(Yakt s bs tx msg fence first owns G)as(Mf & _).
pose proof G as(h0 & old0 & fresh0 & warm0 & H0 & A & Limit & BsF & TxF & Fence & Top & Further & _).
unfold Yj;rewrite(Keep fence(w2n first-w2n fence)_ Reg);[exact AK|].
unfold YA;rewrite Yq by lia;lia.
Qed.
End Qbnd.

Module Q7v.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qcu QcA Qdw QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr QaA3 Qawj.
Import QfU QFs Qbq Qkj Qayj Q4B QawZ QaEW QaoK Qb1 Qap Qjn QYN QKy.
Import QlA QjZ QYs QaL Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT Qi5 QZb.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QbU QaE QZ0 Qcl Q4i Qiy Qm3 Qa1 QdW Qfc QdH QbK Qqv.
Import QTv Q4U.
Import QT8 QQk Qsi.
Import QUP.
Import QUX Q0v Qfe.
Import asm.
Import Qaau QbD QcZ.
Import QaX QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QsF QaY QnG Qbc Qdl.
Import Qabx QcD QhY Qbe.
Import QeQ QpO QkX Qhz.
Import Q7j.
Import QaTG.
Import Qbc4.
Import ffi.
Import Qun QBa QbV QfD QvX.
Import Qeq Qrd QwK Qca QaK Qek Qbp Qay QaC.
Import QH6 QiV.
Import QcW Qs4.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd.
Import Qa2 Qdu QHd QGL QgS.
Import QfF Qel Qjp.
Import Qcc QHG Qmo QbF.
Import QJ5 QAA QwQ QeO.
Import Qs9 Qq1.
Import QcR QrV Qeh Qbl.
Import Qce Qbw Qbv QaV.
Import QcY Qv5 QDt Qok.
Import QkO QhG QKw.
Import Qmn QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qcv Qagd Qbr QaF QaJ.
Import QND Q8m Qjb QaP.
Import QacA.
Import QXc QRT.
Import QnH.
Import Qy7.
Import QHM QHN.
Import QO2 Qt4 Qxf QiM.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz.
Import Qaop.
Import QaMH QiN QaA1.
Import QaFe.

Import QbN.
Import QaHn QMu Q7R.
Import Qast QacV Qajz Qj6 Qag6.
Import QVo QPB.
Import QAY.
Import QaMg Q57 QCy Q9N Qm7.
Import Qcd QeE Qjc Qim QbW Qbx Qc9.
Import QfC Qf1 Qcm QaS QbC QEc.
Import Qadg Qakf.

 
Import Qbnd.
Section SelectedAccessTable.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
Lemma YaLF {F}(s:state 64 F)h r msg:YaM s h r ->Yj s msg selected=Word(Yv r) ->tracked s msg r.
Proof. exact(YffN s h r msg selected selected_access). Qed.
Lemma YFv {F} p q(s t:state 64 F):reached p s q t ->be t=be s.
Proof.
intros At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
Lemma YjKl(msg:word 64)off:w2n msg+176<=dimword 64 ->List.In off[104;112;120;168] ->(msg+n2w selected)%w<>(msg+n2w off)%w.
Proof.
intros Fit In E;apply(f_equal w2n)in E;assert(selected=152 \/selected=160)by exact selected_access;rewrite !Yaiz in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma Yg3b {F}(s t:state 64 F)bs tx msg fence first owns r:
YaR s bs tx msg fence first owns ->tracked s msg r ->owns fence(w2n first-w2n fence) ->
(forall hp,Yo s hp ->forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YQ8 s t r.
Proof.
intros G Tr Reg Low;pose proof(Yakt s bs tx msg fence first owns G)as(Fit & _).
pose proof G as(h0 & o & f & w & H0 & Al & Lim & BsFit & TxFit & Fence & Top & First & _).
destruct(YcRY s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(Yc1 s hp r b len Rd Sg)as(Lo & Hi).
unfold YA in C;apply(Low hp H);[lia|].
intros off In E;apply(f_equal w2n)in E;rewrite Yaiz in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(Ap _ _ b len Reg Sg)as[L|L];destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma Yflu {F}(s t:state 64 F)bs tx msg fence first owns hp:
YaR s bs tx msg fence first owns ->Yo s hp ->
(forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
Yj t msg selected=Yj s msg selected.
Proof.
intros G H Obl;pose proof(Yakt s bs tx msg fence first owns G)as(Fit & _).
pose proof G as(h0 & o & f & w & H0 & Al & Lim & BsFit & TxFit & Fence & Top & First & _).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
unfold Yj;apply Obl;[rewrite Yaiz by lia;lia|intros off In;exact(YjKl msg off Fit In)].
Qed.
Theorem Yc59 {F}(en s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop)r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->
Yj en child 112=Word msg ->reached YaF en YnU s ->
owns fence(w2n first-w2n fence) ->YaR s bs tx msg fence first owns ->
evaluate(YnU,s)=(None,t) ->tracked s msg r ->
YQ8 s t r /\Yj t msg selected=Yj s msg selected /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M Ev Cells Fr Link At Reg G Run Tr;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbD k _(Ybw k 0)YnU Checks s t _(YN _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I). }
split;[apply(Yg3b s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yo in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(Yflu s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Theorem YcOJ {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv r:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaF en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->
Yj en child 112=Word msg ->reached YaF en Yfn s ->
owns fence(w2n first-w2n fence) ->YaR s bs tx msg fence first owns ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->tracked s msg r ->
YQ8 s t r /\Yj t msg selected=Yj s msg selected /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Tr.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbD k _(Ybw k 6)Yfn Checks s t _(YN _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:YdX Yfn s(Yl7 a(memory s a))Yfn).
{ refine(YxF _ _ _(Yws a(memory s a))YZj _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold YZj in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure u z o(YN _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+ destruct p;try discriminate Direct;unfold Yl7 in *;rewrite(YbFI en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I). }
split;[apply(Yg3b s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yo in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(Yflu s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Lemma YiJd {F}(u v:state 64 F)child fee:YG child ->mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(Yaah fee,u)=(None,v) ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) /\globals v=globals u.
Proof.
intros Fr Mu Eu Fee;destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & Gl & Keep);split;[|exact Gl].
intros a Low;pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ydex {F}(copied last:state 64 F)child tab(key stop:word 64)bs tx msg fence first(owns:word 64->N->Prop)(h:word 64)r:
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 tab ->Yj copied msg 152=Word tab ->YaR copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
owns key(w2n stop-w2n key) ->aligned 3 key ->w2n key+24<=w2n stop ->
YaM copied h r ->Yj copied msg selected=Word(Yv r) ->w2n h<=w2n key ->(selected=152 ->Yas r<=24) ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
exists top r',YaM warmed top r' /\Yv r'=Yv r /\Yas r'=Yas r /\
Yj warmed msg selected=Word(Yv r) /\forall hp,Yo warmed hp ->w2n top<=w2n hp.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Room Ak Gap Tr W Hk Bytes Run.
set(before:=fun s:state 64 F=>YaM s h r /\Yj s msg selected=Word(Yv r) /\forall hp,Yo s hp ->w2n h<=w2n hp).
set(after:=fun s:state 64 F=>exists top r',YaM s top r' /\Yv r'=Yv r /\Yas r'=Yas r /\
Yj s msg selected=Word(Yv r) /\forall hp,Yo s hp ->w2n top<=w2n hp).
assert(Heap0:forall hp,Yo copied hp ->w2n h<=w2n hp).
{ intros hp Hp;pose proof G as(h1 & o & f & w & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Hp,H1;rewrite Hp in H1;injection H1 as <-;pose proof(Bounds _ _ Room);lia. }
refine(YbGV copied last child tab key bs tx msg fence first owns before after M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ _ Run).
- intros s Mem Gl Dom Byte;split;[exact(Yed copied s h r Tr Dom Byte(fun b len c _ _=>f_equal(fun m=>m c)Mem))|split].
+ unfold Yj;rewrite Mem;exact W.
+ intros hp Hp;apply Heap0;unfold Yo in *;rewrite<-Gl;exact Hp.
- intros s t fee Ms Es Gs Fee(Trs & Ws & Hs).
destruct(YiJd s t child fee Fr Ms Es Fee)as(Low & Gl).
pose proof(evaluate_invariants _ _ _ _ Fee)as(Dom & _ & Byte & _).
pose proof Gs as(h1 & o & f & w & H1 & _ & L1 & _ & _ & _ & Top & First & _).
pose proof(Hs h1 H1)as Hh;change(w2n Yy)with scratchStart in L1.
split;[|split].
+ apply(Yed s t h r Trs Dom Byte);intros b len c Sg C;apply Low.
pose proof(Yil s h r b len Trs Sg);unfold YA in C;lia.
+ unfold Yj;rewrite Low;[exact Ws|].
pose proof(Yakt s bs tx msg fence first owns Gs)as(MF & _);rewrite Yaiz by lia;lia.
+ intros hp Hp;apply Hs;unfold Yo in *;rewrite<-Gl;exact Hp.
- intros s t Ms Ks Es Ss Vs Gs Warm(Trs & Ws & Hs).
destruct selected_access as[Chosen|Chosen].
+ unfold after;rewrite Chosen in *.
rewrite Vs in Ws;injection Ws as Et.
pose proof Gs as(h1 & o & f & w & H1 & A1 & L1 & BsFit & TxFit & Fence & Top & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds _ _ Room)as(_ & _ & KeyTop).
pose proof(YpT s h key r Hk Trs)as Trk.
assert(Ea:eval s(Var Local(strlit "daddr"))=Some(ValWord key))by exact Ks.
assert(S168:Yj s child 168=Word(Yv r))by(rewrite<-Et;exact(proj2 Ss)).
destruct(YioP s t(Var Local(strlit "daddr"))child r key h1 Ms Ea Es S168 Trk Ak H1 A1 ltac:(lia)L1(Bytes eq_refl)Warm)
as(top & r' & Pt & _ & _ & E1 & E2 & _ & Tr' & _ & Frame & _ & _ & _).
exists top,r';split;[exact Tr'|split;[exact E1|split;[exact E2|split]]].
* assert(Trk2:tracked s msg r)by(apply(YffN s h r msg 152(or_introl eq_refl)Trs);rewrite<-Et;exact Vs).
destruct(YcRY s bs tx msg fence first owns r Gs Trk2)as(hp & _ & _ & Ap).
pose proof(Bounds _ _ Reg)as(Fb & Fl & Ft).
pose proof(Yakt s bs tx msg fence first owns Gs)as(MF & _).
unfold Yj;rewrite(Frame fence(w2n first-w2n fence)(msg+n2w 152)%w Fb Fl ltac:(lia)).
-- rewrite<-Et;exact Vs.
-- intros b n0 c k0(-> & ->)Sg;exact(Ap _ _ c k0 Reg Sg).
-- unfold YA;rewrite Yaiz by lia;lia.
* intros hp Hp;unfold Yo in Hp,Pt;rewrite Hp in Pt;injection Pt as ->;lia.
+ unfold after;rewrite Chosen in *.
destruct(YlKt s t child tab key bs tx msg fence first owns h r Ms Ks Es Ss Vs Gs
Bs Tx Reg Fit Query Warm Trs Ws)as(Tt & SlotT & Gt).
exists h,r;split;[exact Tt|split;[reflexivity|split;[reflexivity|split;[exact SlotT|]]]].
intros hp H;destruct Gt as(top & o & f & w & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
unfold Yo in H,Pt;rewrite H in Pt;injection Pt as <-;pose proof(Limits _ _ Room);lia.
- intros s(Trs & Ws & Hs);exists h,r;exact(conj Trs(conj eq_refl(conj eq_refl(conj Ws Hs)))).
Qed.
Lemma Ycmz:YjK[] (Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma Ycmy:YhO(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma YxX:excludes_site YlV Yl9(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Theorem Yiot input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let base:=YR bs pl rows n bo arr tx log builder fence first in let owns:=Yag base key stop in
YaR warmed bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjb,warmed)=(None,fin) ->
tracked warmed msg r ->
exists post last,reached Yjb warmed YnU post /\evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\
YaR post bs tx msg fence first owns /\YQ8 warmed post r /\Yj post msg selected=Yj warmed msg selected /\
(forall low,YaG low(globals warmed) ->YaG low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(Yn _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yakt warmed bs tx msg fence first owns G)as(MF & _).
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>
pose proof(YfV9 input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(Yn _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Call Tr)as Ks;
destruct(Ydsp input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(Yn _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Call)as(Ge & Wd & _);
assert(Floor':forall low,YaG low(globals ex) ->YaG low(globals ef))by(intros low L;exact(Yhk _ ex ef low val(proj1 Mw)Ycmz Ycmy YxX L Call))
end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_ & _ & Byte & _).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yj;apply Wd;left;unfold YA;rewrite Yaiz by lia;lia.
Qed.
Theorem YiYq input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
Yc8 gate child msg ->evaluate(Ye3,gate)=(Ydq false rv,ended) ->
YaM gate h r ->Yj gate msg selected=Word(Yv r) ->(forall hp,Yo gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yas r<=24) ->
exists top r',YaM ended top r' /\Yv r'=Yv r /\Yas r'=Yas r /\
Yj ended msg selected=Word(Yv r) /\forall hp,Yo ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
YaR u bs tx msg fence first base ->YaM u top r' ->Yv r'=Yv r ->Yas r'=Yas r ->
Yj u msg selected=Word(Yv r) ->(forall hp,Yo u hp ->w2n top<=w2n hp) ->
exists top r',YaM ended top r' /\Yv r'=Yv r /\Yas r'=Yas r /\
Yj ended msg selected=Word(Yv r) /\forall hp,Yo ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply(YaLF u top r' msg Tu);rewrite E1;exact Wu).
destruct(YcOJ start en u ended lower child bs tx msg fence first base rv r' M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks & W152 & Hp & Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YP _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(Yed u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yo in *;rewrite<-Hp;exact H. }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Finish gate h r(Yn _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey & Gcop & Around).
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg & o & f & w & Hgp & Alg & Lg & BsFit & TxFit & Fence & Top & First & _).
unfold Yo in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as <-.
pose proof(Yakt gate bs tx msg fence first base G)as(MF & _).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YFv _ _ _ _ Where)as Bc.
assert(Trc:YaM copied h r).
{ apply(Yed gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(Yil gate h r b len Trg Sg);unfold YA in C;lia. }
assert(Wc2:Yj copied msg selected=Word(Yv r)).
{ unfold Yj;rewrite Around;[exact Wg|left;rewrite Yaiz by lia;lia]. }
destruct(Ydex copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & top & r1 & Tr1 & E1 & E2 & W1 & H1).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply(YaLF warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(Yiot input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)
as(post & z & Stores & Done & Back & Gz & Kz & Wz & Hz & Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YP _ _ _ _ Done Mp)as Mz.
assert(Trp:YaM post top r1)by(apply(Yed warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yj post msg selected=Word(Yv r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yo post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw & _ & _ & _ & Hw & _ & Lw & _).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' & Hp' & Lo & _).
intros hp Hh;unfold Yo in Hh;rewrite Hh in Hp';injection Hp' as <-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply(YaLF post top r1 msg Trp);rewrite E1;exact Wp).
destruct(Yc59 en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(Yn _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr & Wr & Hr & Br).
assert(Trz:YaM z top r1)by(apply(Yed post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yj z msg selected=Word(Yv r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yo z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yo in *;rewrite<-Hr;exact Hh).
pose proof(YaGz en post z child bs tx msg fence first owns Me Ev Cells Fr Link(Yn _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaR end_arm bs tx msg fence first base).
{ change(YaR(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YzY z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yl end_arm=Yl z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaM end_arm top r1).
{ apply(Yed z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yj end_arm msg selected=Word(Yv r))by(change(Yj(Yl end_arm)msg selected=Word(Yv r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yo end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yo(Yl end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(Yn _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
 
Theorem Yivo input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
evaluate(YaF,en)=(Ydq false rv,ended) ->
YaM en h r ->Yj en msg selected=Word(Yv r) ->Yo en h ->(selected=152 ->Yas r<=24) ->
exists top r',YaM ended top r' /\Yv r'=Yv r /\Yas r'=Yas r /\
Yj ended msg selected=Word(Yv r) /\forall hp,Yo ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & Hp0 & _ & Hlim & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yl ex=Yl en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaM ex h r).
{ apply(Yed en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply(YaLF ex h r msg Trx);change(Yj(Yl ex)msg selected=Word(Yv r));rewrite SFx;exact W).
pose proof(YfV9 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Trf:YaM ef h r)by exact(Yed ex ef h r Trx Dom Byte Ks).
assert(Hx:YaG(w2n h)(globals ex)).
{ change(YaG(w2n h)(globals(Yl ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yo in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as <-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(Yhk _ ex ef(w2n h)val(proj1 Mx)Ycmz Ycmy YxX Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ destruct(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(SFg:Yl gate=Yl ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaM gate h r).
{ apply(Yed ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yj gate msg selected=Word(Yv r)).
{ unfold Yj;rewrite Obs;[exact W|left;unfold YA;rewrite Yaiz by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yo gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yo(Yl gate)hq)in Hq;rewrite SFg in Hq;change(Yo ef hq)in Hq.
destruct Hf as(hq' & Hq' & Lo & _);unfold Yo in Hq;rewrite Hq in Hq';injection Hq' as <-;exact Lo. }
destruct(YiYq input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)
as(top & r' & Trz & E1 & E2 & Wz & Hz).
assert(SFe:Yl ended=Yl z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(Yed z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yj(Yl ended)msg selected=Word(Yv r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yo(Yl ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTable.
End Q7v.

Module Qaci.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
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
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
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
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import Qap QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qcl Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF QbF QeG Qwg QKj.
Import Qahg Qwd Qyu Qe0 Qb1.
Import Qcd QeE Qjc Qim QmD Qakd Q8I.
Import Qadg Qakf Q7v.

 
Lemma YcGf {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:
YcR s bs pl rows n bo arr tx log builder msg fence first ->Yj s msg 152=Word tab ->Yd5 s tab ->
exists hp q,Yo s hp /\YaM s hp q /\Yv q=tab /\Yas q<=24.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Slot Empty.
unfold message_access_rows in Warm.
destruct warm as[|y0 l0];[inversion Warm|].
inversion Warm as[|a0 b0 l1 l2 R0 W1];subst.
destruct R0 as((_ & S0) & Size & _);change(Yj s msg 152=Word(Yv y0))in S0;rewrite S0 in Slot;injection Slot as E0.
assert(Iy:List.In y0((old++fresh)++y0::l0))by(apply in_or_app;right;left;reflexivity).
destruct(proj1(proj1 Group y0 Iy))as(Base & W & St & C).
exists hp,y0;split;[exact H|split;[split;[exact(conj Base(conj W(conj St(YJM _ _ _ _ _ _ C))))|left;rewrite E0;exact Empty]|split;[exact E0|]]].
rewrite Size;cbn;lia.
Qed.
Lemma Yd9M {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:
YcR s bs pl rows n bo arr tx log builder msg fence first ->Yj s msg 160=Word tab ->Yd5 s tab ->
exists hp q,Yo s hp /\YaM s hp q /\Yv q=tab.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Slot Empty.
destruct(Ybg s msg message_access_rows warm(Build_record_table 160 52 56 4)Warm(or_intror(or_introl eq_refl)))
as(pre & item & post & Formula & (Cell & Width & Stride)).
destruct Cell as(_ & W);change(Yj s msg 160=Word(Yv item))in W;rewrite W in Slot;injection Slot as Eq.
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Formula;apply in_or_app;right;now left).
destruct(proj1(proj1 Group item Member))as(Base & Wide & St & C).
exists hp,item;split;[exact H|split;[split;[exact(conj Base(conj Wide(conj St(YJM _ _ _ _ _ _ C))))|left;now rewrite Eq]|exact Eq]].
Qed.
Import QzA.
Theorem YdM0 selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
YaM s h r ->Yj s msg selected=Word(Yv r) ->Yo s h ->(selected=152 ->Yas r<=24) ->
evaluate(preparation,s)=(None,t1) ->
YcR t1 bs pl rows n bo arr tx log builder msg fence first /\
exists top r' hp,YaM t1 top r' /\Yv r'=Yv r /\Yas r'=Yas r /\
Yj t1 msg selected=Word(Yv r) /\Yo t1 hp /\w2n top<=w2n hp /\w2n hp<=w2n Yy.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YP _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1 & _ & Byte1 & _).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
unfold Yo in Hs,H;rewrite Hs in H;injection H as <-.
destruct(YaQ YI preparation s)as(j & Wk).
destruct(YCh s t1 j(proj1 M)Prep Wk)as[(Same & _)|(depth & finish & value & i & Cde & Eq & PrepRun & _ & End & _ & Dd & Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(YbuE s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);
first[exact Al|lia|exact Dom1|exact Byte1|unfold Yo;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(Yed s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yj;rewrite Mem;exact W|split;[unfold Yo;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(Ybiy s)as PrepR.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
assert(Args:YfK depth msg bs)by(unfold YfK,Yj in *;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yo;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YFv _ _ _ _(Yn _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YBJ s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
destruct(YO5 false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yaj dispatch child 112 msg)by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:YfK dispatch msg bs)by(change(YfK(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcR dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Yc8 dispatch child msg).
{ change(Yc8(Yl dispatch)child msg);rewrite Frame;change(Yc8 depth child msg);unfold Yc8,Yj in *;now rewrite Mem,Gl. }
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Me);apply(Yca dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaN _ _ _ _ Child)as EndTime.
destruct(evaluate(Yax,s))as[res eof]eqn:Whole in EndTime;cbn[snd]in EndTime.
pose proof(evaluate_clock _ _ _ _ Whole)as T.
assert(Ord:Yf0 dispatch(child+n2w 168)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaM dispatch h r).
{ apply(Yed s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YFv _ _ _ _(Yn _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yj dispatch msg selected=Word(Yv r))by(unfold Yj;rewrite SFd;exact W).
assert(Hd:Yo dispatch h)by(unfold Yo;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ PrepR(Yn _ _ _ _ _ _ Visit At)))as SysD.
destruct(Yivo selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)
as(top & r' & Tre & E1 & E2 & We & He).
pose proof(Yls4 input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he & _ & _ & _ & He' & Ale & Hie & _).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_ & _ & ByteE & _).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YFv _ _ _ _(Yn _ _ _ _ _ _ PrepR Visit))). }
pose proof(YP _ _ _ _ Eval Me)as Mend.
split.
{ apply(YbuE ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');
first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yo;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(Yed ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yj;rewrite MemT,MF;exact We|]]].
assert(Ht:Yo t1 he)by(unfold Yo in *;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.












 
End Qaci.

Module Qad4.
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
Import Qakd QkD QbK Qbq Qb1 QbF QeG Qwg QY QcX QG Qaj QQ Qab QaQ Qcl QT QN Qav QKj Qag Qac QcB QJ Qau QdC QaB.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
 
Theorem Yb2l {F}(x y:state 64 F)child rec:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdJ child ->Ybd x ->
(YjC x child \/exists m,Yj x child 112=Word m /\YfGM y x m) ->
evaluate(start_call,x)=(None,y) ->YjAf x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),YeuT in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:Yx y=Yx z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m & Ptr & C)].
- exact(Yknb en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(Yi1B y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm & Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byt & _).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(YiQp en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
 


 


 
Lemma YeEu {F}(launch t:state 64 F)ret:
evaluate(Ycq,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(YDi,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(YaB start_call YDi launch t ret eq_refl Run). Qed.
End Qad4.

Module Qadh.
Import QdE.
Import QaQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG QbB Qag.
Import SourceSemantics.
Import lemmas.
Import QY.
Import alignment.
Import QbD.
Import Qdy.
Import QmN.
Import Qft Qfc.
Import Qkj.
Import Qcl.
Import extra.
Import option.
Import QhL.
Import asm.
Import list.
Import alist.
Import Q8I.
Import QfD.
Import QmU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QY.
Import Qag.
Import QaQ QJ.
Import Qft QbD.
Import alist.
Import Qaf Qcl QG.
Import QhL.
Import QfD.
Import QbB.
Import QmU.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qai QdE.
Import QbA.
Import Qkj.
Import QDD QbB QmU Qdy Qfc QmN Q8o QfD.


 
Lemma YeuJ {F}(o:state 64 F)body ls rt:code o=Yi ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->
body=YfI /\exists msg,Ya o(strlit "msg")msg.
Proof.
intros C(vs & A & L & _).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals o)(strlit "msg"))as[v|]eqn:V in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(YfI,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as <- _ _|discriminate L].
split;[reflexivity|].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye4 v(eq_sym Sh))as(w & ->);exists w;exact V.
Qed.


 
End Qadh.

Module Qaqu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H QjX.
Theorem YjDr input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yg0 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys /\
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup /\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys YkT ready /\follows_route YFr YkT ready Yg0 wrapper /\Yl ready=Yl codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
Yo st cur /\aligned 3 cur /\w2n cur<=w2n Yy /\
Ya sys(strlit "target")target /\ Ya st(strlit "addr")target /\Yo sys owner /\clock wrapper<=clock sys /\YrV st owner ct ce /\YOD st owner tab cur ct ce /\
(forall h,Yo fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(YrV fin owner ct ce ->YrV lookup owner ct ce) /\
(forall h lim bs bt,Yo fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YDP fin lim bs bt ->
exists next,Yo lookup next /\w2n h<=w2n next<=w2n Yy /\YDP lookup lim bs bt) /\
forall h,Yo fin h ->w2n cur<=w2n h<=w2n Yy ->YOD fin owner tab cur ct ce ->exists next,Yo lookup next /\w2n h<=w2n next<=w2n Yy /\YOD lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(YktM start wrapper(proj1 M)Site)as(sys & mid & ex & ef & target & ev & mark & after & Root & Path & New & ExFrame & _ & Target & Key & E & Mark & FirstVisit & result & value & Tail & Time & lookup & codefin & cv & Look & Code & CodeKey & (ready & AtReady & ReadyPath & ReadyFrame) & Credit & Slice & Mem & Carry).
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M B Root New E Key Mark)as(owner & hp & src & frontier & Map & Low & Before & Sh & Lim & G & Hp & Slot & Live & Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w & endp & (Field & WriteFit & ks & ns & ord & half & Lay & Head & Empty & _) & Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(YcW mark after None _ _ Mark)as(pc & l & sh & rv & z & Ent & Ev & Fr & Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yl mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YN _ _(proj1 M)_ _ Root). }
destruct(YbPu _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second & done_ & fin & rv & K & Frame & Run & DoneVisit & Rest & FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YaaC _ _ _ _ _ Path).
destruct(Yd24 start sys mid mark after second done_ target lower owner hp M B Root New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base & Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct & ce & Later & Gap & Bound').
assert(Row:YzJ done_ owner ct ce cr).
{ apply(YcWr second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold YkQ;lia|cbv[cr record_offset];lia|change(Yaj(Yl second)owner 8 src);rewrite Frame;exact Slot|change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live|change(YzJ(Yl second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ycxn start sys mid M B Fresh New)as(o & h & Tx & Hmid & Align & Size & Ordered).
pose proof(Ydvy start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold Yo in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as <-.
destruct(fresh_tx_site_heap start sys Qc1.fresh_tx_call M B eq_refl Fresh)as(base & Ptr & Floor & _).
unfold Yo in Ptr,Base;rewrite Ptr in Base;injection Base as <-.
assert(Older:w2n target+27<=w2n base)by(exact(Yjea input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yaj second base 8 src)by(change(Yaj(Yl second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YGA second h src 20 24).
{ change(YGA(Yl second)h src 20 24);rewrite Frame;change(YGA after h src 20 24).
destruct Live as(ks' & ns' & ord' & half' & pos' & next' & R & N & Count & Positive & Ak & An & Ao & End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(Yg22 second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur & Hcur & Al & Limit & Ts & Slot' & L).
assert(Ls:YGA second frontier src 20 24)by(change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(Yg21 second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other & Hother & Own).
unfold Yo in Hother,Hcur;rewrite Hcur in Hother;injection Hother as <-.
exists sys,done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(Yn _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YBe _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+ destruct(YcW second done_ None _ _ Run)as(pc & l & sh & r & z & Ent & Ev & Fr & Loc);unfold Ya;rewrite Loc;exact K.
+ assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yo fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result f)by(change(Yo(Yl result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n & Pn & FitsN & Tf & Df & Bf & Keep).
change(memaddrs lookup=memaddrs(Yl fin) /\be lookup=be(Yl fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yl fin)a);rewrite <-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
* intro Rf;apply(Carry h base ct ce);[change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yo(Yl ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(YrV(Yl result)base ct ce);rewrite FinalFrame;exact Rf].
* split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++ change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++ change(Yo(Yl result)f);rewrite FinalFrame;exact Hf.
++ change(YDP(Yl result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result floorp)by(change(Yo(Yl result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next & Hn & OrderedEnd & Tsame & Dom & Byte & Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YOD result base src cur ct ce)by(change(YOD(Yl result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(YbkQ result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.

Theorem YjDJ input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yg0 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys /\
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup /\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys YkT ready /\follows_route YFr YkT ready Yg0 wrapper /\Yl ready=Yl codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
Yo st cur /\aligned 3 cur /\w2n cur<=w2n Yy /\
Ya st(strlit "addr")target /\Yo sys owner /\clock wrapper<=clock sys /\YrV st owner ct ce /\YOD st owner tab cur ct ce /\
(forall limit,w2n limit<=w2n owner ->Ycw sys limit ->Ycw st limit) /\
(YrV fin owner ct ce ->YrV lookup owner ct ce) /\
(forall h lim bs bt,Yo fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YDP fin lim bs bt ->
exists next,Yo lookup next /\w2n h<=w2n next<=w2n Yy /\YDP lookup lim bs bt) /\
forall h,Yo fin h ->w2n cur<=w2n h<=w2n Yy ->YOD fin owner tab cur ct ce ->exists next,Yo lookup next /\w2n h<=w2n next<=w2n Yy /\YOD lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
destruct(YjDr input ctxt s0 k wrapper lower D Site U P Cut)as(sys & st & fin & rv & lookup & codefin & cv & ready & target & owner & tab & ct & ce & cur & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & TargetSys & Target & Base & SysTime & Cr & Ar & FinFrame & Prefix & Rest).
exists sys,st,fin,rv,lookup,codefin,cv,ready,target,owner,tab,ct,ce,cur.
do 17(split;[assumption|]). split;[|exact Rest].
intros limit Cut' Prior;apply(sponge_prefix_frame sys st limit owner);try assumption.
apply Prefix;destruct Prior as(bs & bt & _ & _ & Low & Gap & Fit & _);assert(112<=w2n YF)by(vm_compute;discriminate);lia.
Qed.
End Qaqu.

Module QaqQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp.
Import Qau Qaj Qaf QaW Q16.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QcqO QfW Qjk QPq Q34 QcF.
Import QlY QPd QfN Qth.
Theorem Yk7u input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycw st limit ->w2n limit<=w2n owner ->YOD st owner tab hp ct ce ->
Yo st hp ->w2n hp<=w2n Yy ->YOD t owner tab hp ct ce.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit R Ptr Hi.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs & block & B & Slot & Low & Gap & Fit & All).
assert(Empty:YyJ st limit block 20 24 YzC)by(first[exact All|exact(proj1 All)]).
destruct(YoL block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en & fin & before & last & v & ReadAt & Fr & Actual & Read & Next & _ & AfterAt & End & Eq)].
- change(YOD(Yl t)owner tab hp ct ce);rewrite Eq;exact R.
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yaj en bs 72 block)by(change(Yaj(Yl en)bs 72 block);rewrite Fr;exact Slot).
assert(Te:YyJ en limit block 20 24 YzC)by(change(YyJ(Yl en)limit block 20 24 YzC);rewrite Fr;exact Empty).
destruct(YetS en fin limit bs block v Me Be Se Low Gap Fit Te Read)as(G & _).
assert(Re:YOD en owner tab hp ct ce)by(change(YOD(Yl en)owner tab hp ct ce);rewrite Fr;exact R).
destruct(YcPc en fin bs block limit 20 24 v Me Be Se Te Read)as(_ & _ & Keep).
assert(Rf:YOD fin owner tab hp ct ce)by(apply(YbkQ en fin owner tab hp ct ce Re);[now rewrite G|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Read))))|intros;apply Keep;lia]).
assert(Rb:YOD before owner tab hp ct ce)by(change(YOD(Yl before)owner tab hp ct ce);rewrite Next;exact Rf).
assert(H:Yo before hp)by(change(Yo(Yl before)hp);rewrite Next;change(Yo fin hp);unfold Yo;rewrite G;change(Yo(Yl en)hp);rewrite Fr;exact Ptr).
assert(Bb:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl before))(strlit "bs")=Some(ValWord bs));rewrite Next;change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite G;exact Be).
pose proof(Yn _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(Yn _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaN _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Yac9 input ctxt s0 k sys after_block_read before D Root Sub)as(b & nib & Bo & Nib & Older);rewrite Bb in Bo;injection Bo as <-.
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
change(YOD(Yl t)owner tab hp ct ce);rewrite Eq;change(YOD last owner tab hp ct ce).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
apply(YbkQ before last owner tab hp ct ce Rb);[|exact Dom|exact Byte|].
+ exact(Yao _ _(proj1 message_transaction_pointer) (after_block_read,before)C eq_refl _ _ End).
+ intros a Lo Room _;apply(YjH before last a rv C);[|exact End].
apply(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Visit H Hi Room Nib);try assumption;lia.
Qed.
End QaqQ.

Module QaqR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp.
Import Qau Qaj Qaf QaW Q16.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QcqO QfW Qjk QPq Q34 QcF.
Theorem YiMW input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycw st limit ->w2n limit<=w2n(owner:word 64) ->w2n owner+72<=w2n(ct:word 64) ->w2n(ce:word 64)<=w2n(hp:word 64) ->
YrV st owner ct ce ->YaG(w2n hp)(globals st) ->
YrV t owner ct ce /\exists bs tab cur,Yo t cur /\w2n hp<=w2n cur<=w2n Yy /\YDP t limit bs tab.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit Gap CodeEnd R(base & Ptr & Floor & Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs & tab & B & Slot & Low & Before & Fit & All).
assert(Empty:YyJ st limit tab 20 24 YzC)by(first[exact All|exact(proj1 All)]).
pose proof(proj1(proj2(proj2 R)))as CFit.
assert(L:YDP st limit bs tab)by(exact(conj B(conj Slot(conj Low(conj Before(conj Fit(or_introl Empty))))))).
destruct(YoL block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en & fin & before & last & v & ReadAt & Fr & Actual & Read & Next & _ & AfterAt & End & Eq)].
- split;[change(YrV(Yl t)owner ct ce);rewrite Eq;exact R|].
exists bs,tab,base;split;[change(Yo(Yl t)base);rewrite Eq;exact Ptr|split;[lia|change(YDP(Yl t)limit bs tab);rewrite Eq;exact L]].
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yaj en bs 72 tab)by(change(Yaj(Yl en)bs 72 tab);rewrite Fr;exact Slot).
assert(Te:YyJ en limit tab 20 24 YzC)by(change(YyJ(Yl en)limit tab 20 24 YzC);rewrite Fr;exact Empty).
destruct(YetS en fin limit bs tab v Me Be Se Low Before Fit Te Read)as(G & Lt).
assert(Re:YrV en owner ct ce)by(change(YrV(Yl en)owner ct ce);rewrite Fr;exact R).
assert(O:Ygtx en owner ct).
{ exists bs,tab,limit;split;[exact Be|split;[exact Se|split;[exact Te|split;[rewrite Yq by(pose proof(w2n_lt ct);lia);lia|lia]]]]. }
pose proof(YfE9 en fin owner ct ce v Me Re O Read)as Rf.
assert(Rb:YrV before owner ct ce)by(change(YrV(Yl before)owner ct ce);rewrite Next;exact Rf).
assert(Lb:YDP before limit bs tab)by(change(YDP(Yl before)limit bs tab);rewrite Next;exact Lt).
assert(H:Yo before base)by(change(Yo(Yl before)base);rewrite Next;change(Yo fin base);unfold Yo;rewrite G;change(Yo(Yl en)base);rewrite Fr;exact Ptr).
pose proof(Yn _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(Yn _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaN _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Yac9 input ctxt s0 k sys after_block_read before D Root Sub)as(b & nib & Bo & Nib & Older).
rewrite(proj1 Lb)in Bo;injection Bo as <-.
pose proof(Ygbl input ctxt s0 k before last base nib owner ct ce lower rv D Visit Rb H Hi ltac:(lia)ltac:(lia)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Prev Saved End ltac:(lia))as Rlast.
destruct(YlQl input ctxt s0 k sys before last base limit bs tab lower rv D Root Sub H Hi ltac:(lia)Lb Prev Saved End ltac:(lia))as(h & Hp & Bounds & Final).
split;[change(YrV(Yl t)owner ct ce);rewrite Eq;exact Rlast|exists bs,tab,h;split;[change(Yo(Yl t)h);rewrite Eq;exact Hp|split;[lia|change(YDP(Yl t)limit bs tab);rewrite Eq;exact Final]]].
Qed.
End QaqR.

Module QaqS.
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
Import Qev Qaq QfL.
Import Qh6 QkA QkP Qc1 QdD Qaf Qaw.
Import QGp QcF.
Import Qbc Qdl Qan.
Import QjW Q5C Q0c.
Lemma Yhgb {F}(s:state 64 F)tab ks ns ord pos size stride cap(hp:word 64) (owns:word 64->N->Prop):
YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->
(forall b len,owns b len ->w2n hp<=w2n b) ->Yvl owns tab stride ks ns ord cap.
Proof.
intros((_ & Nend & _) & Gap & Kend & _)End Above b len Own;specialize(Above _ _ Own).
unfold Ynz;repeat split;right;lia.
Qed.
Lemma YjQK {F}(s:state 64 F)hp bs tab(owns:word 64->N->Prop):
YDP s hp bs tab ->(forall b n,owns b n ->w2n hp<=w2n b) ->Yxu s hp bs tab owns.
Proof.
intros(B & S & Low & Gap & Fit & Shape)Above;split;[exact B|split;[exact S|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n Own;right;specialize(Above _ _ Own);lia.
- destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _)|(ks & ns & ord & half & pos & next & Ready & Props)].
+ left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exact(Yhgb s _ _ _ _ _ _ _ _ hp owns Lay End Above).
+ right;exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Props)].
destruct Props as(_ & _ & _ & _ & _ & _ & End);exact(Yhgb s _ _ _ _ _ _ _ _ hp owns(proj1(proj1 Ready))End Above).
Qed.
Theorem YjQD {F}(s t:state 64 F)hp owner tab stop buf ret bs bt limit:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YrV s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
YDP s limit bs bt ->w2n limit<=w2n buf ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YDP t limit bs bt.
Proof.
intros M H Hi Row Low Gap Stop K End Layout Before Run.
set(owns:=fun b:word 64=>fun n:N=>w2n limit<=w2n b).
apply(YbLu t limit bs bt owns).
exact(YgxH s t hp owner tab stop buf ret bs bt owns limit M H Hi Row Low Gap Stop K End
(YjQK s limit bs bt owns Layout(fun b n A=>A))Before ltac:(unfold owns;lia)Run).
Qed.
End QaqS.

Module Q36.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qalp Qdm Qb2 Qf5.
Import Qdy Qcp QGp Q16.
Import Qaz Qb4 QKr Qev Qaj9.
Import Qir QiH.
Import Qcm QaoJ Qrw.
Import Qac Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Theorem YdAX input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yg0 wrapper ->lower<=clock wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists sys ready,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys /\
reached(Yh guestFn_process_unchecked_system_transaction)sys YkT ready /\follows_route YFr YkT ready Yg0 wrapper /\
((exists bs bt buf owner addr ct ce limit next,Yo ready next /\w2n next<=w2n Yy /\w2n limit<=w2n next /\(w2n buf+64<=w2n owner /\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\
YDP ready buf bs bt /\YOD ready owner addr limit ct ce /\(YrV ready owner ct ce \/Ya6G ready owner ct ce)) \/exists first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first /\Yd9j first sys).
Proof.
intros D start Site Cut U P.
destruct(YjDJ input ctxt s0 k wrapper lower D Site U P Cut)as(sys & st & fin & rv & lookup & codefin & cv & ready & target & owner & addr & ct & ce & limit & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & Target & Base & SysTime & Cr & Ar & Prefix & Carry & Slice & AM).
exists sys,ready;split;[exact Root|split;[exact Ready|split;[exact Route|]]].
destruct(Yjci input ctxt s0 k sys lower D Root ltac:(lia)U P)as(first & buf & Visit & Key & Shape & Cases).
destruct Cases as[->|Past];[left|right;exists first;auto].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yhfx start sys M(Yad _ _ _ D)Root)as(key & base & H & Gap & Stable).
unfold Yo in H,Base;rewrite Base in H;injection H as <-.
pose proof(Stable _ _(reached_root _ _))as B;rewrite Key in B;injection B as <-.
pose proof(Prefix buf ltac:(lia)Shape)as St.
pose proof Ar as(_ & _ & O & T & CE & Limit & _).
pose proof(Yk7u input ctxt s0 k sys st fin target rv lower buf owner addr limit ct ce D Root At Target Run ltac:(lia)U P St ltac:(lia)Ar Ptr Hi)as Rf.
assert(Credit:YaG(w2n limit)(globals st))by(exists limit;split;[exact Ptr|lia]).
destruct(YiMW input ctxt s0 k sys st fin target rv lower buf owner ct ce limit D Root At Target Run ltac:(lia)U P St ltac:(lia)ltac:(lia)Limit Cr Credit)as(R & bs & bt & cur & Ph & Bounds & L).
destruct(AM cur Ph Bounds Rf)as(next & Pn & Room & A').
destruct(Slice cur buf bs bt Ph(proj2 Bounds)ltac:(lia)L)as(n & Other & _ & Bl).
unfold Yo in Pn,Other;rewrite Pn in Other;injection Other as <-.
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Look)).
pose proof(Carry R)as Rl;pose proof(Stable _ _ Look)as Sk.
assert(Low:88<=w2n owner)by(destruct Shape as(b & x & _ & _ & Low & Gap' & Fit & _);assert(88<=w2n YF)by(vm_compute;discriminate);lia).
pose proof(YhxS lookup codefin next owner ct ce buf cv addr limit Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)A' Code)as Adone.
pose proof(YjQD lookup codefin next owner ct ce buf cv bs bt buf Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Bl(N.le_refl _)Code)as Bdone.
destruct(Yf98 lookup codefin next owner ct ce buf cv Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Code)as(Post & Cdone).
exists bs,bt,buf,owner,addr,ct,ce,limit,next;split;[change(Yo(Yl ready)next);rewrite Frame;exact Post|split;[lia|split;[lia|split;[exact(conj Gap(Stable _ _(Yn _ _ _ _ _ _ Ready(Yd3 _ _ _ _ _ Route))))|]]]].
change(YDP(Yl ready)buf bs bt /\YOD(Yl ready)owner addr limit ct ce /\(YrV(Yl ready)owner ct ce \/Ya6G(Yl ready)owner ct ce));rewrite Frame;auto.
Qed.
End Q36.

Module Qaep.
Import QCy.
Import QdE.
Import QaQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbt QU.
Import Parameters.
Import QG QQ Qag.
Import QaZ Qa8 Qad Qae.
Import SourceSemantics.
Import Qab Qaj QaI.
Import lemmas.
Import Qau QY.
Import Qaw.
Import alignment.
Import Qdy.
Import QmN QLi Qo8.
Import Qft Qfc.
Import Qkj.
Import Qcl.
Import extra.
Import option.
Import Qi9.
Import QCt QcD.
Import asm.
Import list.
Import alist.
Import Qadg.
Import QfD.
Import Qf0.
Import Qnc.
Import QbA.
Import Q8o.
Import Qadh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qcl QaQ QG Qag.
Import asm.
Import QU.
Import QfD.
Import Qa8.
Import Qdy QaZ.
Import QY Qf0 Qaw Qae QQ Qbt.
Import Parameters.
Import lemmas.
Import Qnc Qi9.
Import QtI.
Import extra.
Import option.
Import Qai Qab.
Import Qad Qau Qaj.
Import SourceSemantics.
Import QaI.
Import alignment.
Import QmN.
Import QtI Qsi Qnc Qbt Qo8 QLi QCy QCt Qi9 QcD QaI.
Import Qcj QbA Qkj QaeH.
Import Qadg Qadh.
Local Opaque Yi guestAst.

 
Definition YaSa {F}(s:state 64 F)(msg bs te tab ak:word 64):=
Yg4 s msg te /\Yaj s msg 152 tab /\Yaj s msg 160 ak /\
Yd5 s tab /\Yd5 s ak /\YfK s msg bs.
Lemma Yd0P {F}(s t:state 64 F)msg bs te tab ak(h:word 64):
YaSa s msg bs te tab ak ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->w2n ak+88<=w2n h ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->YaSa t msg bs te tab ak.
Proof.
intros((Mf & Gap & Mte & Zte) & (D1 & C1) & (D2 & C2) & E1 & E2 & (ptr & Pl & Ph & R24 & R32 & R104 & R136 & Rz))L1 L2 L3 Dm Keep.
pose proof(w2n_lt h)as Hh.
assert(Cell:forall b off,w2n b+off+8<=w2n h ->Yj t b off=Yj s b off).
{ intros b off B;unfold Yj;apply Keep;rewrite Yaiz by lia;lia. }
split;[split;[exact Mf|split;[exact Gap|split;[rewrite Cell by lia;exact Mte|rewrite Cell by lia;exact Zte]]]|].
split;[split;[rewrite Dm;exact D1|rewrite Cell by lia;exact C1]|].
split;[split;[rewrite Dm;exact D2|rewrite Cell by lia;exact C2]|].
split;[unfold Yd5 in *;rewrite Cell by lia;exact E1|].
split;[unfold Yd5 in *;rewrite Cell by lia;exact E2|].
exists ptr;split;[exact Pl|split;[exact Ph|]].
split;[rewrite Cell by lia;exact R24|split;[rewrite Cell by lia;exact R32|split;[rewrite Cell by lia;exact R104|split;[rewrite Cell by lia;exact R136|]]]].
intros j J;rewrite Cell by lia;exact(Rz j J).
Qed.
Lemma YcC7 {F}(s t:state 64 F)msg bs te tab ak:
YaSa s msg bs te tab ak ->memory t=memory s ->memaddrs t=memaddrs s ->YaSa t msg bs te tab ak.
Proof.
intros((Mf & Gap & Mte & Zte) & (D1 & C1) & (D2 & C2) & E1 & E2 & (ptr & Pl & Ph & R24 & R32 & R104 & R136 & Rz))Mem Dm.
unfold YaSa,Yg4,Yaj,Yd5,YfK,Yj in *;rewrite Mem,Dm.
repeat split;try assumption;exists ptr;repeat split;assumption.
Qed.
Lemma YaKu {F} q(s t:state 64 F):follows_route[seq_first;conditional_no]YdI s q t ->t=s.
Proof.
intros(b & u & Db & Run & b2 & u2 & Db2 & Run2 & _ & ->).
rewrite(proj2 Ytt)in Db;cbn[descend]in Db;injection Db as <-.
rewrite(proj2 Ytt)in Run;inversion Run;subst.
inversion Run2;subst;reflexivity.
Qed.
 
End Qaep.
