From Candidate Require Import ProofBatch0047 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0009 ProofBatch0035 ProofBatch0067 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0068 ProofBatch0043 ProofBatch0013 ProofBatch0000 ProofBatch0055 ProofBatch0015 ProofBatch0014 ProofBatch0030 ProofBatch0004 ProofBatch0063 ProofBatch0023 ProofBatch0005 ProofBatch0074 ProofBatch0078 ProofBatch0071 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0011 ProofBatch0001 ProofBatch0029 ProofBatch0018 ProofBatch0060 ProofBatch0037 ProofBatch0059 ProofBatch0008 ProofBatch0058 ProofBatch0028 ProofBatch0034 ProofBatch0003 ProofBatch0007 ProofBatch0024 ProofBatch0016 ProofBatch0045 ProofBatch0046 ProofBatch0026 ProofBatch0036 ProofBatch0072 ProofBatch0052 ProofBatch0049 ProofBatch0076 ProofBatch0070 ProofBatch0025 ProofBatch0073 ProofBatch0077 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0065 ProofBatch0041 ProofBatch0061 ProofBatch0056 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0019 ProofBatch0027 ProofBatch0020 ProofBatch0062 ProofBatch0075.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaSs.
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

Import Qix.
Theorem Yb8F {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top(X:word 64->N->Prop)extra(post:word 64->(word 64->N->Prop)->(word 64->Prop)->YzA->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
Yje s bs tx msg owns X ->
(forall parts records zones old fresh,extra hp parts records zones ->YcF s hp dir parts records zones ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->
YcS s hp(Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) ->
exists more rs zs,YoA hp parts records zones more rs zs /\YcF t top dir more rs zs /\post top more rs zs) ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b n,YV ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YA b n a ->memory t a=memory s a) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns post.
Proof.
intros owns M(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & Evidence) & IX)H Stop Al Span Cover DirCover IxCover G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,YhQ bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold YhQ;tauto. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
destruct(DirCover parts records zones old fresh Evidence Dir B T Group Sep)as(more & rs & zs & Step & Dt & Post).
assert(Protect:forall b k,Ycr parts records zones b k ->Ycr more rs zs b k).
{ intros b k O;pose proof O as((q & m & Q & A & E) & _);pose proof(proj1(proj2(proj2(proj2 Dir)))q m Q).
apply(YVE hp _ _ _ _ _ _ _ _ O ltac:(lia)Step). }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t top r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YzQ t top more rs zs msg).
{ split;[exact(Protect _ _(proj1 Heat))|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|intros b k S;apply Protect;exact(YaiY s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I b k S)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,more,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply Yki;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I b k S;apply Protect;exact(Sep r I b k S).
- rewrite G by(cbn;tauto);exact Name.
- intros b k S;apply Protect;exact(Safe b k S).
- exact(YauQ hp dir _ _ _ _ _ _ floor Floor Bound Step).
- destruct Regions as(Bs & TxR & Ce & Bu & Ky);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- exact(conj(conj(Protect _ _ Packet)HeatT)Post).
Qed.
End QaSs.

Module Qch0.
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
Import Qasg QarK QXE QRf QbI QUT Qao6 QS5 QPj QaL Qad Qae QU QJ Qaf QaO QNM Qaa Qac QQ QN QT QZ QY.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiBD {F}(s t:state 64 F)ad tab1 ret:
mapped s ->Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(Y3h,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,YzJ caller ad tab1 l1(Build_record_table 0 32 32 4) /\Yb0r caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached Y3h s YVS caller /\evaluate(YVS,caller)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\mapped caller /\Ya caller(strlit "ad")ad /\Yo caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n Yy /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->YcRo caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(Yd1u s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem & KA1).
destruct(Yebb u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2 & KA2).
destruct(YdtI v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & HA & KA3 & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:YzJ v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(YaMN u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YzJ v ad tab l1(Build_record_table off 32 32 4) ->
YzJ caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(YaMN v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split.
{ apply(YaMN v caller ad tab1 l1 l1 0[16;24;32]Mv Mc T1v);try lia;try solve[cbn;intuition lia];exact Keep3. }
split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yq in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qch0.

Module QMy.
Import Base Classical.
Import words.
Import panSem.
Import QzT Quo QaI Qc9 QfJ Qe2 Qaq Qh6 Qad Qae QU Qco QfL Qds QY.
Open Scope N_scope.

Import QAQ QnS Qc4 Qx1 Qang.
Lemma YT9 {F}(s:state 64 F)hp dir P vals ks ns ord half b n:
accounts_at s hp dir P vals ks ns ord half ->
Ytq dir ks ns ord(2*half)24 b n ->YRO s hp dir 20 24 P b n.
Proof.
intros[(Ly & Head & _ & Min & _ & _ & _ & End & Sep)|
(pos & next & Sep & ((Ly & Head) & _) & _ & _ & Min & _ & _ & _ & End & _)]Piece.
- exists ks,ns,ord,(n2w 0),(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
- exists ks,ns,ord,pos,(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
Qed.

Lemma Yd7U {F}(s:state 64 F)hp dir P vals ks ns ord half parts records zones b n ad k p len:
accounts_at s hp dir P vals ks ns ord half ->Ytq dir ks ns ord(2*half)24 b n ->
YcF s hp dir parts records zones ->records ad ->zones ad k p len ->YS b n p len.
Proof.
intros AT Seg(_ & _ & _ & _ & Index & Lists)Rec Zone.
destruct(catalog_coverage _ _ _ _ _ Lists ad k p len Rec Zone)as(q & span & Protected & Start & End).
pose proof(YT9 s hp dir P vals ks ns ord half b n AT Seg)as Piece.
pose proof(YIf s hp dir parts(YacP s parts(fun _ x=>records x))P b n q span Index Piece Protected)as[Before|After];unfold YS;lia.
Qed.
End QMy.

Module Qbdj.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import QzT QnS QMy QAQ Qaq Qe2 QaI Qim Qx1 Qc4 QbT QT Qad QU QY QQ Qae.
Open Scope N_scope.

Lemma Yhv0 {F}(s:state 64 F)hp tab P Q v w:
sourceBase<=w2n tab ->YYY s hp tab P v ->YYY s hp tab Q w ->
YYY s hp tab(fun b len=>P b len \/Q b len)v.
Proof.
intros Low A B;destruct(YI1 _ _ _ _ _ A)as(ks & ns & ord & half & AT).
apply(Y0C _ _ _ _ _ ks ns ord half).
assert(Sep:Yvl(fun b len=>P b len \/Q b len)tab 24 ks ns ord(2*half)).
{ apply Y6C;intros b n[Own|Own]c k Seg.
- exact(proj2(proj2(proj2(Ya1L s hp tab P v ks ns ord half Low AT c k Seg)))b n Own).
- exact(YIf s hp tab Q w P c k b n B(YT9 s hp tab P v ks ns ord half c k AT Seg)Own). }
destruct AT as[(Ly & Hd & Em & Mn & Ak & An & Ao & End & _)|
(pos & next & _ & Ready & Nx & Twice & Mn & Ak & An & Ao & End & Rows)].
- left;exact(conj Ly(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- right;exists pos,next;exact(conj Sep(conj Ready(conj Nx(conj Twice(conj Mn(conj Ak(conj An(conj Ao(conj End Rows))))))))).
Qed.

Definition YaX4 {F}(s:state 64 F)(hp tab key:word 64):=
exists(Q:word 64->N->Prop)vals,YYY s hp tab Q vals /\
(forall b len,Q b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall a,Yct key 20 a ->exists b len,Q b len /\YA b len a.

Lemma YgC8 {F}(s t:state 64 F)hp top tab key:
YaX4 s hp tab key ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YaX4 t top tab key.
Proof.
intros(Q & vals & A & Fits & Cover)Grow Dom Byte Keep.
exists Q,vals;split;[exact(YaS0 s t hp top tab Q Q vals vals A Grow Dom Byte(fun b len O=>or_introl O)(fun v O=>O)Keep)|].
split;[intros b len O;specialize(Fits b len O);lia|exact Cover].
Qed.

Lemma YfAI {F}(s:state 64 F)hp tab parts records zones key:
YcF s hp tab parts records zones ->
(forall a,Yct key 20 a ->exists b len,parts b len /\YA b len a) ->YaX4 s hp tab key.
Proof.
intros(_ & _ & _ & Fits & Index & Lists)Cover.
exists parts,(YacP s parts(fun _ ad=>records ad));exact(conj Index(conj Fits Cover)).
Qed.

Theorem YfmQ {F}(s t:state 64 F)heap acc owns vals key ad ret:
YYY s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
YaX4 s heap acc key ->w2n key+20<=dimword 64 ->
Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n acc ->
mapped s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->Ya s(strlit "value")ad ->vals ad ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n Yy /\YYY t stop acc owns vals /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros State Bounds(Q & vs & Other & QB & Qry)Fit Hp Al Limit Base M T K V Own Run.
destruct(Yd8d s t heap acc(fun b len=>owns b len \/Q b len)vals key ad ret
(Yhv0 s heap acc owns Q vals vs Base State Other)
ltac:(intros b len[I|I];[apply Bounds|apply QB];exact I)
ltac:(intros a W;destruct(Qry a W)as(b & n & I & C);exists b,n;exact(conj(or_intror I)C))
Fit Hp Al Limit Base M T K V Own Run)as(top & H & A & Span & Both & Keep).
exists top;refine(conj H(conj A(conj Span(conj _(fun b n a I=>Keep b n a(or_introl I)))))).
exact(YaS0 t t top top acc _ owns vals vals Both(N.le_refl _)eq_refl eq_refl(fun b n I=>or_introl(or_introl I))(fun v I=>I)(fun a _=>eq_refl)).
Qed.
End Qbdj.

Module QdpO.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qch0 QpL.
Import Qbdj.
Theorem YllR {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->YiX s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
YaX4 s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(YUw,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows', (exists r l,ptr=heap /\ rows' ptr r /\(forall p q,rows' p q ->rows p q \/(p=ptr /\q=r)) /\Yj t ptr 16=Word l /\
forall c k,YV r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YE3 rows' ptr /\
Yfd X s0 t heap' rows' R out /\YiX t heap' acc rows' R X.
Proof.
intros Inv(Acc & Base & AS)M K Q Fit Run.
pose proof Inv as(G & Reg);pose proof Reg as(Below & Data & Disj & Formed & Ro & Hp & Al & Limit).
pose proof(Ydgp s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1 & _ & O3).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & CallA & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_ => destruct(YdK en z(n2w 40)val(proj1 M)eq_refl CallA)as(p & Ptr & Grow & Lim2 & -> & Mem & Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yo in Hp';rewrite Hp' in Ptr;injection Ptr as <-.
set(tab1:=Yaa heap(n2w 40))in *.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(YP _ _ _ _ CallA M).
assert(He:Yo entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite Yrf by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ & _ & BeZ & _).
destruct(YiBD entry u heap tab1 _ Me He ltac:(unfold sourceBase in *;lia)Lim2 ltac:(apply aligned_align)(YaS _ _ _)Grow Tail)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & Extent & HA & KA & At & Pub & FrU & Mc & AdC & Hc & Bd1 & Bd2 & Bd3 & Bd4 & Bd5 & Bd6 & Bd7 & (Bd8 & Bd9) & Before & Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries & Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yam _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YcF8 X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1 & _ & Lfirst & _).
destruct T1 as((Dom0 & Cell0) & T88 & Empty1).
destruct(YclX caller l1 tab1 R YzC ltac:(unfold sourceBase in *;lia) (proj2(proj2 Extent))
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks & ns & ord & half & St & Segs).
assert(Upper:forall c k,YV(fresh_row tab1 ks ns ord half)c k ->w2n c+k<=w2n l1).
{ intros c k S;exact(proj2(proj2(YAV caller l1 _ c k(proj1(proj2 St))S))). }
assert(StHigh:Yahw caller stop(fresh_row tab1 ks ns ord half)R).
{ destruct St as(Width & Ready & Apart & Own);exact(conj Width(conj(Yqf caller l1 stop _ Ready ltac:(lia))(conj Apart Own))). }
set(rn:=fresh_row tab1 ks ns ord half)in *.
assert(Cell:memory caller heap=Word(Yv rn)).
{ unfold Yj in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(Yd6x X s0 caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)
Cell DomH StHigh ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap /\q=rn))in *.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y4x caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YA in Ca;lia. }
assert(InvC:Yfd X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:YYY caller stop acc(Yuv rows' R X)(YE3 rows')).
{ apply(YaS0 s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r & H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec & r & [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold YVS in Pub.
destruct(YaB(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid & CallP & Back).
destruct(call_none _ _ _ _ CallP)as(b2 & ls2 & rt2 & v2 & z2 & EntryP & BodyP & ->).
pose proof EntryP as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YaKO in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in * end.
destruct(YfmQ en2 z2 stop acc(Yuv rows' R X)(YE3 rows')key heap v2 ASc(YadU X s0 caller stop rows' R out InvC)
(YgC8 s caller heap stop acc key Q ltac:(lia)DomC BeC MemKeep)Fit Hc AlC Bd9 ltac:(lia)Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2 & Ht2 & At2 & Bound2 & AS2 & Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2 & _ & Be2 & _).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as <-.
pose proof(Yao(strlit "bal_accounts")YgW Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yl(set_locals(locals caller)z2)=Yl z2)by reflexivity.
assert(FinalFrame:Yl u=Yl z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
exists stop2,rows';split.
{ exists rn,l1;split;[reflexivity|split;[right;split;reflexivity|split;[intros p q D;exact D|split]]].
- change(memory u(heap+n2w 16)%w=Word l1);rewrite(f_equal(fun st=>memory st(heap+n2w 16)%w)FinalFrame:memory u _=memory z2 _).
rewrite(Keep2 heap 24 _);[exact(proj1(proj2(proj1 Lfirst)))|right;right;exists heap,rn;split;[right;auto|right;auto]|].
unfold YA;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia.
- intros c k In;pose proof(Segs c k In);split;[change(w2n tab1<=w2n c)in H;lia|exact(Upper c k In)]. }
split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:Yl u=Yl z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(YrS X s0 z2);[transitivity(Yl u);[reflexivity|exact Fin]|].
split;[exact(YbS1 X s0 caller z2 stop stop2 rows' R G2 ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:YiX z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with |-YiX ?T _ _ _ _ _=>change(YiX(Yl T)stop2 acc rows' R X);
replace(Yl T)with(Yl z2)by(rewrite <-Fin;reflexivity)end.
exact AI.
Qed.
End QdpO.

Module Qbf1.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qch0 QpL.
Import QdpO.
Import Qbdj.
Theorem YhbJ {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->YiX s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
YaX4 s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\Yj t ptr 16=Word l /\forall c k,YV q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\Yj t ptr 16=Word l /\forall c k,YV r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
Yfd X s0 t heap' rows' R out /\YiX t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc & Base & AS).
rewrite ensure_body_exact in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YaSZ s heap acc rows R X AS)as Outer.
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfd X s0 s1 heap rows R out)by exact(YrS X s0 s s1 heap rows R out F1 Inv).
assert(A1:YiX s1 heap acc rows R X)by(change(YiX(Yl s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YD1).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite Yrf by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(Ya8K _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YQM en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YbOu _ _ _ _ Gd)as Fu.
exists heap,rows;split;[intros;left;assumption|];split;[lia|split;[intros rec r H;exact H|split;[destruct Own as(r & H);exists r;exact(conj H(or_introl H))|split]]].
+ apply(YrS X s0 s1);[exact Fu|exact I1].
+ lazymatch goal with |-YiX ?T _ _ _ _ _=>change(YiX(Yl T)heap acc rows R X);
replace(Yl T)with(Yl s1)by(rewrite <-Fu;reflexivity)end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YbxW _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
assert(Q1:YaX4 s1 heap acc key)by(change(YaX4(Yl s1)heap acc key);rewrite F1;exact Q).
destruct(YllR X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q1 Fit Tail)as(heap' & rows' & (r & l & Eq & Row & Class & Field & Bounds) & Le & Incl & Own & I2 & A2).
exists heap',rows';split;[intros p q Member;destruct(Class p q Member)as[Old|(-> & ->)];[now left|right;exists l;auto]|];split;[exact Le|split;[exact Incl|split;[exists r;split;[exact Row|right;exists l;exact(conj Eq(conj Field Bounds))]|split]]].
+ apply(YrS X s0 u);[reflexivity|exact I2].
+ lazymatch goal with |-YiX ?T _ _ _ _ _=>change(YiX(Yl T)heap' acc rows' R X);
replace(Yl T)with(Yl u)by reflexivity end.
exact A2.
Qed.

Theorem YllQ {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->YiX s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b n,X b n /\YA b n a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\Yj t ptr 16=Word l /\forall c k,YV q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\Yj t ptr 16=Word l /\forall c k,YV r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
Yfd X s0 t heap' rows' R out /\YiX t heap' acc rows' R X.
Proof.
intros Group Accounts M Key Query Fit Run.
refine(YhbJ X s0 s t heap rows R out acc key ptr Group Accounts M Key _ Fit Run).
exists(Yuv rows R X),(YE3 rows);split;[exact(proj2(proj2 Accounts))|split].
- exact(YadU X s0 s heap rows R out Group).
- intros a W;destruct(Query a W)as(b & n & I & C);exists b,n;exact(conj(or_intror(or_introl I))C).
Qed.
End Qbf1.

Module QaIL.
Import Base Classical.
Import words.
Import panSem.
Import Qc4 QgC QmA Qxe Qaq QY QaHs QvM Qar QnP QpL QNM Qcd.
Open Scope N_scope.

Theorem YeTo {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr:
Yfd X origin s hp rows R out ->YcF s hp tab parts records zones ->
YcF u h tab more rs zs ->YoA hp parts records zones more rs zs ->
Ycwq u ptr records zones rs zs ->
(forall p r,nextrows p r ->rows p r \/exists l,p=ptr /\ptr=hp /\Yj u ptr 16=Word l /\
forall c k,YV r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
YkA rows R records zones ->YkA nextrows R rs zs.
Proof.
intros Group Cat Dir(_ & GrowRecords & GrowZones) (Created & NewZones)Registry Apart c k Source.
destruct Cat as(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit]).
assert(Carry:w2n c+k<=w2n hp ->(R c k \/exists p r,rows p r /\YV r c k) ->
(forall ad,rs ad ->YS ad 40 c k) /\forall b len,YJH rs zs b len ->YS b len c k).
{ intros End Member;destruct(Apart c k Member)as(OldRec & OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p & r & Member & Seg)].
- apply Carry;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|auto].
- destruct(Registry p r Member)as[Was|(l & -> & -> & Field & Ext)].
+ apply Carry;[|right;exists p,r;auto].
destruct(proj1(proj1(proj1 Group))p r Was)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(YAV s hp r c k Ready Seg))).
+ destruct(Ext c k Seg)as(Low & High);split.
* intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b & n & O & Start & End);specialize(Bounds b n O);left;lia.
* intros b len Known;destruct(NewZones b len Known)as[(p & j & Old & Z)|(l' & Seen & Start)].
-- specialize(Limit p j b len Old Z);left;lia.
-- rewrite Field in Seen;injection Seen as <-;right;lia.
Qed.

Theorem YeTp {F}(s:state 64 F)hp tab parts records zones rows rows' R R':
YcF s hp tab parts records zones ->YkA rows R records zones ->
(forall c k,R' c k -> R c k \/w2n hp<=w2n c) ->
(forall p r,rows' p r ->forall c k,YV r c k ->
(exists old,rows p old /\YV old c k) \/w2n hp<=w2n c) ->
YkA rows' R' records zones.
Proof.
intros(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit])Apart Regions Registry c k Source.
assert(New:w2n hp<=w2n c ->(forall ad,records ad ->YS ad 40 c k) /\
forall b len,YJH records zones b len ->YS b len c k).
{ intros Start;split.
- intros ad Old;destruct(Recs ad Old)as(b & n & O & B & E);specialize(Bounds b n O);left;lia.
- intros b len(p & j & Member & Z);specialize(Limit p j b len Member Z);left;lia. }
destruct Source as[L|(p & r & Member & Seg)].
- destruct(Regions c k L)as[Old|Above];[apply Apart;auto|exact(New Above)].
- destruct(Registry p r Member c k Seg)as[(old & O & Sg)|Above];[apply Apart;right;exists p,old;auto|exact(New Above)].
Qed.
End QaIL.

Module QbhX.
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
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qar QY QaIK QaHs.
Import Qbf1 QaIL QvM.
Theorem Yllm {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yww s ->
Yfd X s0 s hp rows R out ->YiX s hp acc rows R X ->YcF s hp acc segments records zones ->
Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b n,X b n /\YA b n a) ->
(forall a,Yct key 20 a ->exists b n,segments b n /\YA b n a) ->
YkA rows R records zones ->evaluate(Yww,s)=(Some(panSem.Return ret),t) ->
exists u last ptr top nextrows more rs zs r,
reached Yww s after_ensure u /\evaluate(after_ensure,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\
Ya u(strlit "ad")ptr /\nextrows ptr r /\rs ptr /\ (rows ptr r \/exists l,ptr=hp /\Yj u ptr 16=Word l /\forall c k,YV r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\Ycwq u ptr records zones rs zs /\YkA nextrows R rs zs /\
Yfd X s0 u top nextrows R out /\ YiX u top acc nextrows R X /\
YoA hp segments records zones more rs zs /\YcF u top acc more rs zs /\
Y43 s u segments /\
w2n hp<=w2n top /\(forall k,k<>strlit "ad" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Base Root Inv AI Cat K Fit QX QC Apart Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(reached_root Yww s)as At;rewrite write_body_shape in At,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & Args & Look & Visit & Call1 & Post & Tail & Exit & Cl).
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[ProofBatch0071.QXE.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct val as[[ptr]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ien:Yfd X s0 en hp rows R out)by exact(YrS X s0 s en hp rows R out eq_refl Inv).
assert(Aen:YiX en hp acc rows R X)by(change(YiX(Yl en)hp acc rows R X);exact AI).
assert(Cen:YcF en hp acc segments records zones)by exact(Yty s en hp acc segments records zones eq_refl Cat).
destruct(YllQ X s0 en mid hp rows R out acc key ptr Ien Aen Ms eq_refl QX Fit Call1)as(top & nextrows & Class & Le & Inc & (r & Fresh & Origin) & Ig & Ag).
pose proof(proj2 Inv)as(_ & _ & _ & _ & _ & H & Al & Limit).
change(reached Yww s(Yh guestFn_bal_ensure_account)en)in Visit.
destruct(Ydl4 initial en mid hp acc segments records zones key ptr M Base(Yn _ _ _ _ _ _ Root Visit)Cen Al Limit eq_refl QC Fit Call1)
as(stop & more & rs & zs & AS & Span & Rec & Ext & Agree & Growth & Private & Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_ & _ & _ & _ & _ & Ph & _);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in * end;exists u,last,ptr,stop,nextrows,more,rs,zs,r.
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YD1|split;[exact Fresh|split;[exact Rec|split;[exact Origin|split;[exact Private|split;[exact(YeTo X s0 s mid hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart)|]]]]]]]]].
split;[exact(YrS X s0 mid u stop nextrows R out eq_refl Ig)|split;[change(YiX(Yl u)stop acc nextrows R X);exact Ag|split;[exact Growth|split;[exact(Yty mid u stop acc more rs zs eq_refl Final)|split;[exact Agree|split;[exact Le|intros name Other;unfold u;rewrite Yrf by exact Other;reflexivity]]]]]].
Qed.
End QbhX.

Module QdpP.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qch0 QpL.
Import QaaM Qli.
Theorem Yll9 {F} X(s0 s t:state 64 F)heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
Yfd X s0 s heap rows R out ->rows rec0 r0 ->
Yoi(Yv r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(YcT a0)(Qar.table_stride r0)key 32 ->
mapped s ->Ya s(strlit "t")(Yv r0) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,(forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\Yv r1=Yv r0 /\Yfd X s0 t stop(Y1V rows rec0 r1)R out.
Proof.
intros a0(G & Reg)H0 Rel M T K V Rv Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Rel,Owned.
destruct(YcE1 s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' & Out).
pose proof(YjU s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->YA b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1 & B2 & B3).
exact(Frame b len x B1 B2 B3(proj1(YeZ R r0)Apart b len Rb)Cx). }
destruct(YF6(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & H & Grows & Fits).
destruct(YYJ s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h & P & Ah).
rewrite H in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Reg':Y4x t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia)Keep).
destruct Rows' as[Same|(nodes & order & stop' & H' & _ & Grown)].
- exists stop,r0;split;[intros;left;assumption|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YdfL X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(Yqf t heap stop r0 Same Grows)|split;[exact Apart|rewrite <-B32;exact Out]]].
- unfold Yo in H';rewrite H in H';injection H' as <-.
set(r1:=Qoi.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,Qoi.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yv]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,YV r1 c k ->YV r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold YV,YJE,Ytq,r1,Qoi.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yv]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YdfL X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.
End QdpP.

Module QdpQ.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM QhU QdK QaS Qoi QrC.



Import Q6e.
Import QnP QaaM Qli QcFm Qmy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdpP.
Theorem YlmK {F} X(s0 s u:state 64 F)rows rec0 r heap R out key:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
Yoi tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(Qar.table_stride r)key 32 ->
evaluate(Ycek,s)=(None,u) ->
exists stop R1 r1,(forall c k,R1 c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YV r1 c k ->YV r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\Yv r1=tab /\Yfd X s0 u stop(Y1V rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold Ycek in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(YqM _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yfd X s0 en1 heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
destruct(Yhcf X s0 en1 u4 rows heap R out val Ie Me(YfkQ X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:Yfd X s0 w hp rows(Y8f R heap data)out)by(apply(YrS X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yrf by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yrf by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YD1).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yrf by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YaKO in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yfd X s0 en2 hp rows(Y8f R heap data)out)by(apply(YrS X s0 w);[reflexivity|exact Iw]).
destruct(Yll9 X s0 en2 z hp rows(Y8f R heap data)out rec0 r key heap v Ie2 H0(YdSi _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Regions & Grow2 & Addr & Inv2).
exists stop,(Y8f R heap data),r1;split;[intros b k[Old|[[-> _]|[-> _]]];auto;right;lia|split;[intros c k Seg;destruct(Regions c k Seg);[left;assumption|right;lia]|]]. split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(YrS X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.
End QdpQ.

Module QdpR.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qch0 QpL.
Import Qakc QdS.
Theorem YhcR {F} X(s0 s u:state 64 F)rows heap R out l idx nv ret:
Yfd X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(YcF3,s)=(Some(panSem.Return ret),u) ->
exists stop R',(forall b k,R' b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\Yfd X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z2 & u6 & Args & Look & Body & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact M.
assert(Ie:Yfd X s0 en heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
destruct(YhsI X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop & base & slots & ptr & -> & Grow & Inv2 & Rb & Start & End & Slots & Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in *.
assert(I6:Yfd X s0 s6 stop rows(YaSv R heap base slots)out)by(apply(YrS X s0 z2);[reflexivity|exact Inv2]).
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply YD1).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite Yrf by discriminate;exact V).
clearbody s6.
destruct(YaB(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7 & Store & Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybc s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_ & Below6 & _).
destruct(Below6 base(slots*40)Rb)as(_ & _ & B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(YKr _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite Yq by lia;lia)Width Store)as(GlobS & Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
pose proof(proj2(Ybi _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite Yq by lia;reflexivity).
pose proof(YhsH X s0 s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia)ltac:(lia)ltac:(lia)Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(YaSv R heap base slots);split;[intros b k[P|[-> [_ Above]]];auto|]. split;[exact Grow|split;[exact Incl|]].
apply(YrS X s0 u7);[reflexivity|exact I7].
Qed.
End QdpR.

Module QcXK.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM QhU QdK QaS Qoi QrC.



Import Q6e.
Import QnP QaaM Qli QcFm Qmy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdpQ QdpR Qakc.
Theorem Ylmt {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
Yoi tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(Qar.table_stride r)key 32 ->
evaluate(YSR,s)=(Some(panSem.Return ret),z) ->
exists stop R' r',(forall c k,R' c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YV r' c k ->YV r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\Yv r'=tab /\Yfd X s0 z stop(Y1V rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfd X s0 en heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(YrS X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yrf by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YD1).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite Yrf by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaB Ycei YcF3 _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold Ycei in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QXE.loc]in Choice.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(YlmK X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)
as(stop1 & R1 & r1 & ListOrigin & RowOrigin & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(YhcR X s0 u3 u2(Y1V rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop & R' & FinalOrigin & Grow & Incl & I4).
exists stop,R',r1;split;[intros c k S;destruct(FinalOrigin c k S)as[P|P];[exact(ListOrigin c k P)|right;lia]|split;[exact RowOrigin|]]. split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(YrS X s0 u2);[reflexivity|exact I4].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Ywi en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(YaCd en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YQM en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:Yfd X s0 s3 heap rows R out)by(apply(YrS X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YD1).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yrf,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yrf,Os2 by discriminate;exact V).
clearbody s3.
destruct(YhcR X s0 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop & R' & FinalOrigin & Grow & Incl & I4).
exists stop,R',r;split;[exact FinalOrigin|split;[intros;auto|]]. split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(YrS X s0 u2);[reflexivity|exact(YhsO X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End QcXK.

Module QdpS.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qch0 QpL.
Import QnS Qagu QcXK Qakc.
Theorem Ylmr {F} X(s0 s3 last:state 64 F)heap1 rows1 R out acc w r slot idx nv ret:
Yfd X s0 s3 heap1 rows1 R out ->YiX s3 heap1 acc rows1 R X ->rows1 w r ->mapped s3 ->
Ya s3(strlit "t")(Yv r) ->Ya s3(strlit "slot")slot ->Ya s3(strlit "idx")idx ->
FLOOKUP(locals s3)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Yct slot 32 a ->exists b n,X b n /\YA b n a) ->
evaluate(YSR,s3)=(Some(panSem.Return ret),last) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n heap1<=w2n c) /\
(forall c k,YV r' c k ->YV r c k \/w2n heap1<=w2n c) /\
w2n heap1<=w2n top /\(forall b len,R b len ->R' b len) /\Yv r'=Yv r /\
Yfd X s0 last top(Y1V rows1 w r')R' out /\ YiX last top acc(Y1V rows1 w r')R' X.
Proof.
intros I3 A3 Hr M3 T3 K3 Id3 V3 Shp QS Rest.
destruct A3 as(Acc3 & Base3 & AS3);destruct(YI1 _ _ _ _ _ AS3)as(ks & ns & ord & half & AT).
set(Y:=Ytq acc ks ns ord(2*half)24).
assert(W:YcdN heap1 rows1 R Y).
{ intros c k Seg;destruct(Ya1L s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YcF7 X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(YfkO _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(Ylmt _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)
as(stop & R' & r' & Lists & Segs & Le & InclR & Addr & I4).
pose proof I3 as((_ & _ & Fz3) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
pose proof(YfkN X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4 & _ & Be4 & _).
set(rows2:=Y1V rows1 w r')in *.
assert(AT4:accounts_at last stop acc(Yuv rows2 R' X)(YE3 rows2)ks ns ord half).
{ apply(Y66 s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply Y6C;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_ & _ & _ & ApR & ApRows).
destruct O as[Rb|[Xb|(rec & q & H & [S'|(-> & ->)])]].
+ exact(ApR b0 n0 Rb).
+ destruct(Ya1L s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_ & _ & _ & Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+ exact(proj1(ApRows rec q H)b0 n0 S').
+ exact(proj2(ApRows rec q H)).
- intros v(q & Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries & Good).
pose proof(Yao(strlit "bal_accounts")YgW Entries(YSR,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,R',r';split;[exact Lists|split;[exact Segs|split;[exact Le|split;[exact InclR|split;[exact Addr|split;[exact I5|]]]]]].
split;[rewrite GA;exact Acc3|split;[exact Base3|exact(Y0C _ _ _ _ _ _ _ _ _ AT4)]].
Qed.
End QdpS.

Module QbhY.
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
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qagu QaX Qakc QnS QNM Qar.
Import QcXJ.
Import QcXK.
Import QdpS.
Theorem Yhbj {F} X(s0 s t:state 64 F)hp rows R out acc ad r slot idx nv ret:
mapped s ->YiX s hp acc rows R X ->Yfd X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->
Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Yct slot 32 a ->exists b n,X b n /\YA b n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n hp<=w2n c) /\
(forall c k,YV r' c k ->YV r c k \/w2n hp<=w2n c) /\
w2n hp<=w2n top /\(forall b len,R b len ->R' b len) /\Yv r'=Yv r /\
Yfd X s0 t top(Y1V rows ad r')R' out /\YiX t top acc(Y1V rows ad r')R' X.
Proof.
intros M AI Inv Hr Ad Slot Index Value Shape Query Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv & last & Read & Rest & ->).
pose proof Inv as(((Rows & _) & _ & Frozen) & _);destruct(Rows ad r Hr)as(Field & InDom & _).
cbn[ProofBatch0071.QXE.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as <-.
set(u:=set_var(strlit "t")(Val(Word(Yv r)))s)in *.
assert(Iu:Yfd X s0 u hp rows R out)by exact(YrS X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yv r))by(unfold u,Ya;apply YD1).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Yrf by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Yrf by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Yrf by discriminate;exact Value).
assert(Au:YiX u hp acc rows R X)by(change(YiX(Yl u)hp acc rows R X);exact AI).
destruct(Ylmr X s0 u last hp rows R out acc ad r slot idx nv ret Iu Au Hr M T K I V Shape Query Rest)
as(top & R' & r' & Lists & Segs & Grow & Incl & Addr & Post & Acc).
exists top,R',r';split;[exact Lists|split;[exact Segs|split;[exact Grow|split;[exact Incl|split;[exact Addr|]]]]].
split;[apply(YrS X s0 last);[reflexivity|exact Post]|change(YiX(Yl last)top acc(Y1V rows ad r')R' X);exact Acc].
Qed.
End QbhY.

Module QaSt.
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
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import QaCj Qbdi QaNk QiI Qxe QdJ QxM QaL QnS Qar Qah.
Import QaEA Qbet.
Import Qbf0 QvM.
Import QbhX QbhY QaIL QNM.
Theorem Yhbi {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yww s ->
Yfd X s0 s hp rows R out ->YiX s hp acc rows R X ->YcF s hp acc parts records zones ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
w2n key+20<=dimword 64 ->(forall a,Yct key 20 a ->exists b n,X b n /\YA b n a) ->
(forall a,Yct key 20 a ->exists b n,parts b n /\YA b n a) ->
(forall a,Yct slot 32 a ->exists b n,X b n /\YA b n a) ->
YkA rows R records zones ->
evaluate(Yww,s)=(Some(panSem.Return ret),t) ->
exists top more rs zs nextregions nextrows,w2n hp<=w2n top /\YoA hp parts records zones more rs zs /\YcF t top acc more rs zs /\YkA nextrows nextregions rs zs /\Yfd X s0 t top nextrows nextregions out /\YiX t top acc nextrows nextregions X.
Proof.
intros M Base Root Inv AI Cat Ad Sl Id V Shape Fit Addr Qc Qs Sites Run.
destruct(Yllm X initial s0 s t hp rows R out acc key ret parts records zones M Base Root Inv AI Cat Ad Fit Addr Qc Sites Run)
as(u & last & ptr & h & nextrows & more & rs & zs & r & Site & Tail & Exit & Ptr & Row & Member & Origin & Created & Private & Iu & Au & Growth & Dir & Agree & PrefixGrow & Loc).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Mu.
pose proof(YiBK X s0 s u hp h rows nextrows R out acc parts records zones more rs zs ptr r Inv Cat Au Row Dir Origin Growth Created Sites)as Disjoint.
assert(K:Ya u(strlit "slot")slot)by(unfold Ya;rewrite Loc by discriminate;exact Sl).
assert(I:Ya u(strlit "idx")idx)by(unfold Ya;rewrite Loc by discriminate;exact Id).
assert(Val:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(rewrite Loc by discriminate;exact V).
destruct(Yhbj X s0 u last h nextrows R out acc ptr r slot idx nv ret Mu Au Iu Row Ptr K I Val Shape Qs Tail)
as(top & R' & r' & ListOrigin & RowOrigin & Grow & Inc & Same & Final & Accounts).
pose proof(proj2 Final)as(_ & _ & _ & _ & _ & Post & _).
pose proof(proj2 Iu)as(_ & _ & _ & _ & _ & H & Al & Limit).
assert(Keep:forall b len,Yea u h acc more rs zs b len ->
forall a,YA b len a ->memory last a=memory u a).
{ intros b len Piece a Cell;destruct(YmL u h acc more rs zs Dir b len Piece)as(Low & Width & Bound).
destruct(Disjoint b len Piece)as(Diff & Lists).
refine(Yhbk X s0 u last h nextrows R out ptr r slot idx nv ret b len a Mu Iu Row Ptr K I Val Shape Qs Low Width Bound Cell Diff _ Tail).
intros c k Only;pose proof(Lists c k Only);unfold YA,YS in *;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Be & _).
assert(Name:FLOOKUP(globals last)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts")).
{ exact(Yao _ _(proj1 accounts_key_preserved)(after_ensure,u)(proj1 Mu)eq_refl _ _ Tail). }
assert(Done:YcF last top acc more rs zs).
{ apply(YoN u last h top acc more more rs zs Dir Mu D Be Post Grow(or_introl eq_refl)Name).
intros b n P a W;exact(Keep b n P a W). }
set(postrows:=Y1V nextrows ptr r').
assert(Separated:YkA postrows R' rs zs).
{ refine(YeTp u h acc more rs zs nextrows postrows R R' Dir Private ListOrigin _).
intros p q[(Ne & Old)|(-> & ->)]c k Seg.
- left;exists q;auto.
- destruct(RowOrigin c k Seg)as[Was|Above];[left;exists r;auto|right;assumption]. }
exists top,more,rs,zs,R',postrows;split;[lia|split;[exact Growth|split;[exact(Yty last t top acc more rs zs Exit Done)|split;[exact Separated|split]]]].
- apply(YrS X s0 last);[exact Exit|exact Final].
- change(YiX(Yl t)top acc postrows R' X);rewrite Exit;exact Accounts.
Qed.
End QaSt.

Module QyA.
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
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX Qarr QG QgC Qes Qd2.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Local Definition add_names:=Eval vm_compute in grow_preparation 18[strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qah.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member Yww)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QbhV QdJ QaCj QgC QpL.
Import QbhW QvM Qix.
Import QaSs QaSt.
Definition YBs {F} X(s:state 64 F)dir out hp(parts:word 64->N->Prop)records zones :=
exists origin registry regions,Yfd X origin s hp registry regions out /\ YiX s hp dir registry regions X /\YkA registry regions records zones.
End QyA.

Module Q25.
Import Base Classical.
Import words.
Import panSem.
Import Qx1 QlE Qmx Qco QaI Qc9 Qds QY Qcd.
Open Scope N_scope.

Lemma YfP9 {F}(s:state 64 F)hp dir parts(records:word 64->Prop):
Ym3 s hp dir 20 24 parts(fun _ p=>records p) ->
YgQ s dir(n2w 20*n2w 8)%w records.
Proof.
intros[(ks & ns & ord & half & Layout & Head & _) |(_ & Vals)].
- destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
exists ns,(n2w 1);split;[exact Nodes|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v Small;change(0<w2n i<1)in Small;lia.
- destruct Vals as(ns & nx & Nodes & Next & Values);exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v I Tag Value;exact(Values i v I Tag Value s(fun _ _ _ _ _=>eq_refl)).
Qed.

Theorem YiuP {F}(s:state 64 F)hp dir parts other(records extra:word 64->Prop):
Ym3 s hp dir 20 24 parts(fun _ p=>records p) -> Ym3 s hp dir 20 24 other(fun _ p=>extra p) ->
Ym3 s hp dir 20 24 parts(fun _ p=>records p /\extra p).
Proof.
intros[Empty|(Live & ns & nx & Ns & Nx & Vals)]More;[now left|right;split;[exact Live|]].
destruct(YfP9 s hp dir other extra More)as(nodes & next & D & E & Added).
destruct D as(_ & D),E as(_ & E);rewrite(proj2 Ns)in D;injection D as <-;rewrite(proj2 Nx)in E;injection E as <-.
exists ns,nx;split;[exact Ns|split;[exact Nx|]].
intros i v I Tag Value u Kept;exact(conj(Vals i v I Tag Value u Kept)(Added i v I Tag Value)).
Qed.
End Q25.

Module QDz.
Import Base Classical.
Import words.
Import panSem.
Import QmA Qxe QfB QY Qae Qc4 Qaq Q25.
Open Scope N_scope.

Definition YFI(az bz:YzA):YzA:=
fun ad kind b len=>Ywc(az ad kind)b len /\Ywc(bz ad kind)b len.
Lemma YfFS {F}(s:state 64 F)az bz ad kind:
let off:=Yvm kind in let width:=Ywv kind in
YJv s(az ad kind)ad off width ->YJv s(bz ad kind)ad off width ->
YJv s(YFI az bz ad kind)ad off width.
Proof.
intros off width(l & buf & n & cap & Slot & Vec & Used & Pos & Width & Lo & More & End & Header & Data)
(l' & buf' & n' & cap' & Slot' & Vec' & Used' & Pos' & _ & _ & _ & End' & Header' & Data').
rewrite Slot in Slot';injection Slot' as <-.
pose proof Vec as(V0 & V8 & V16);destruct Vec' as(V0' & _ & V16').
rewrite V0 in V0';injection V0' as <-;rewrite V16 in V16';injection V16' as E.
assert(C:cap<dimword 64 /\cap'<dimword 64)by(pose proof(w2n_lt Yy);nia).
rewrite !N.mod_small in E by lia;subst cap'.
exists l,buf,n,cap;split;[exact Slot|split;[exact Vec|split;[exact Used|split;[exact Pos|split;[exact Width|split;[exact Lo|split;[exact More|split;[exact End|split]]]]]]]].
- exists l,24;split;[exact(conj Header Header')|lia].
- exists buf,(cap*width);split;[exact(conj Data Data')|lia].
Qed.

Theorem Yh6S {F}(s:state 64 F)hp parts other records extra az bz:
account_list_catalog s hp parts records az ->account_list_catalog s hp other extra bz ->
account_list_catalog s hp parts(fun p=>records p /\extra p)(YFI az bz).
Proof.
intros[L R C A P B] [L' R' C' A' P' B'];constructor.
- intros ad[Known Other]k;apply(YfFS s az bz ad k(L ad Known k)(L' ad Other k)).
- intros ad[Known _];exact(R ad Known).
- intros ad k b len[Known _] [(v & n & Z & Low & High)_].
destruct(C ad k v n Known Z)as(x & size & Own & Start & End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len[Known _] [Other _] [(v & n & Z & Low & High)_].
destruct(A ad peer k v n Known Other Z);unfold YS;lia.
- intros ad peer k j[Known _] [Other _]Ne b len q size[(v & n & Z & Low & High)_] [(w & m & Q & Start & End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YS;lia.
- intros ad k b len[Known _] [(v & n & Z & Low & High)_];specialize(B ad k v n Known Z);lia.
Qed.
Theorem YbWr {F}(s:state 64 F)hp dir parts other records extra az bz:
YcF s hp dir parts records az ->YcF s hp dir other extra bz ->
YcF s hp dir parts(fun p=>records p /\extra p)(YFI az bz).
Proof.
intros(H & Name & Low & Bounds & Index & Lists)(_ & _ & _ & _ & Index' & Lists').
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- exact(YiuP s hp dir parts other records extra Index Index').
- exact(Yh6S s hp parts other records extra az bz Lists Lists').
Qed.
End QDz.

Module QaAB.
Import Base Classical.
Import words.
Import panSem.
Import QDz Qes Qix QyA Qc4 QaG Qpv QdU Qd2 Qxe QqU Qem QjO QvM Qaq QMW Qad QY Qae.
Open Scope N_scope.

Theorem YgQu {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X out hp privateParts privateRecords privateZones:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YcF s hp dir privateParts privateRecords privateZones ->
YBs X s dir out hp privateParts privateRecords privateZones ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YBs X s dir out).
Proof.
intros(T & h & parts & records & zones & old & fresh & index & H & Dir & B & Tx & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)
Private(origin & registry & R & Before & Accounts & Own).
pose proof(proj1 Private)as P;unfold Yo in H,P;rewrite H in P;injection P as <-.
set(rs:=fun p=>records p /\privateRecords p);set(zs:=YFI zones privateZones).
assert(Protect:forall b k,Ycr parts records zones b k ->Ycr parts rs zs b k).
{ intros b k(C & A & Z);split;[exact C|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v & size & Known & Lower & Upper)_];destruct(Z p j v size O Known);unfold YS;lia. }
assert(JoinDir:YcF s h dir parts rs zs)by exact(YbWr s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:Yvr dir rs zs floor).
{ destruct Floor as(Low & FloorRecord & Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q & len & Known & L & U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YzQ s h parts rs zs msg).
{ destruct Heat as(C & warm & W & Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Live & Tab);split;[exact Live|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:YkA registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR & PZ);split;[intros p[_ O];exact(PR p O)|].
intros b len(p & j & [_ O] & _ & q & size & Z & Low & High).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YS;lia. }
split;[exact T|exists h,parts,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|exists origin,registry,R;auto].
Qed.
End QaAB.

Module Qbb6.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou Qfb QdB.
Import QbSp QcrV Q3T.
Lemma Yhve {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:
mapped s ->YcF s hp tab segments records zones ->records ad ->
eval s(RField 1(loc "m"))=Some(ValWord ad) ->Ya s(strlit "which")(n2w(Yvm k)) ->
Ya s(strlit "esz")(n2w(Ywv k)) ->Ya s(strlit "idx")idx ->
evaluate(YaQ5 false,s)=(Some(panSem.Return rv),t) ->forall a,(forall p len,zones ad k p len ->YS a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir A Read Off Width Id Run a0 Away.
destruct(Ydl _ _ _ _ _(YlT(Yahp false)eq_refl)Run)as(u & Step & End).
destruct(YcW s u None(strlit "bal_list_remove_idx")(YcyI false)Step)as(b & ls & sh & v & fin & (vs & Args & Look & Tick) & Call & Frame & Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(Ywv k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as <-.
destruct(Yhm _ _ _ E)as(l & ->).
destruct(YarT s _ l E)as(a & Addr & _ & Cell);destruct(YDM s _ _ _ Addr)as(p & delta & P & D & Eq).
rewrite Read in P;injection P as <-;change(eval s(loc "which")=Some(ValWord(n2w(Yvm k))))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(Yc5Z s(zones ad k)ad(Yvm k)(Ywv k)l hp
(catalog_lists _ _ _ _ _ Lists ad A k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Lists ad k p len A Z))
as(d & n & cap & Order & Before & Old & (p & len & P & PL & PH) & (q & size & Q & QL & QH) & (Words & Used & Cap & WidthPos & Span & Rest)).
destruct Words as(Data & Count & Capacity).
assert(Small:Ywv k+32<dimword 64 /\ w2n d+n*Ywv k<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;destruct k;cbn[Ywv]in *;nia).
assert(Diff:a0<>(l+n2w 8)%w).
{ intros Eq;subst a0;specialize(Away p len P);unfold YS in Away;rewrite(Yq l 8)in Away by(pose proof(w2n_lt d);lia);lia. }
assert(Outside:w2n a0+8<=w2n d \/ w2n d+n*Ywv k<=w2n a0).
{ specialize(Away q size Q);unfold YS in Away;nia. }
pose proof(YbDl entry fin l d n(Ywv k)v(proj1 M)eq_refl eq_refl Data Count WidthPos(proj1 Small)(proj2 Small)Call a0 Diff Outside)as Keep.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
change(memory(Yl u)a0=memory s a0);rewrite Frame;exact Keep.
Qed.
End Qbb6.

Module Qbdk.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou QdB.
Import QbaP Qs5 QFe QWF Qac QajD.
Import Qbb6.
Theorem Yd7L {F}(s t:state 64 F)hp tab segments records zones k key idx rv:
mapped s ->YcF s hp tab segments records zones ->Ya s(strlit "addr")key ->
Ya s(strlit "which")(n2w(Yvm k)) ->Ya s(strlit "esz")(n2w(Ywv k)) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->forall a,(forall ad p len,records ad ->zones ad k p len ->YS a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir Key Off Width Id Run a0 Away;pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(Yahq false)s)Run)
as(vs & b & ls & rt & val & z & last & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn[Yc5o Yc5m extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in * end.
pose proof(YAJ get z _(proj1 M)Call)as Fr.
destruct(YOj _ _ _ Call)as[->|(st & v & Site & LoadedValue & ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[YaDC set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[Yb8P evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YaQ4 false))in Tail;cbn[YaQ4 YaDC Ybxw evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry)with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YaQ5 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-.
change(memory(Yl t)a0=memory(Yl s)a0);rewrite Exit;change(memory(Yl z)a0=memory(Yl s)a0);now rewrite Fr.
- destruct(Yhm _ _ _ LoadedValue)as(ad & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn[YaDC set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[Yb8P evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YaQ4 false))in Tail;cbn[YaQ4 YaDC Ybxw evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry)with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YaQ5 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(YaQ5 false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(YbbZ s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout & Values).
pose proof(YQM get z tab key ad records(proj1 M)eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn[YaDC set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(memory(Yl t)a0=memory s a0);rewrite Exit.
transitivity(memory entry a0);[|change(memory(Yl z)a0=memory(Yl s)a0);now rewrite Fr].
refine(Yhve entry last hp tab segments records zones k ad idx rv(path_mapped _ _ _ _ M At)
(Yty s entry hp tab segments records zones Fr Dir)A _ _ _ _ Tail a0(fun p len Z=>Away ad p len A Z)).
+ cbn[eval loc];rewrite Row;reflexivity.
+ unfold Ya;rewrite Local by discriminate;exact Off.
+ unfold Ya;rewrite Local by discriminate;exact Width.
+ unfold Ya;rewrite Local by discriminate;exact Id.
Qed.
End Qbdk.

Module QaKe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qim QnP QpL QnS QNM QUC Qi4 QanY Qad Qh6 Qe2 Qae Qaq QaL Qar Qxe QvM QyA QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Theorem Yda6 {F} X Y(origin s t:state 64 F)hp top rows R out dir ks ns ord half parts records zones:
Yfd X origin s hp rows R out ->YkA rows R records zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->sourceBase<=w2n dir ->
accounts_at s hp dir(Yuv rows R X)(YE3 rows)ks ns ord half ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n a,Yuv rows R(fun _ _=>False)b n ->YA b n a ->memory t a=memory s a) ->
(forall b n a,Ytq dir ks ns ord(2*half)24 b n ->YA b n a ->memory t a=memory s a) ->
Yazu Y top rows R ->
Yvl(Yuv rows R Y)dir 24 ks ns ord(2*half) ->
YBs Y t dir out top parts records zones.
Proof.
intros((G & _ & _) & Reg)Private Acc Low AT H Al Span Dom Byte Name Keep Table Sep DirSep.
assert(Empty:Y63(fun _ _=>False)s s hp rows R).
{ split;[exact G|split;intros b n Bad;contradiction]. }
pose proof(YbS1(fun _ _=>False)s s t hp top rows R Empty(proj1 Span)Dom Byte Keep)as After.
exists t,rows,R;split;[split|split;[|exact Private]].
- split;[exact(proj1 After)|split;[exact Sep|intros b n a O W;reflexivity]].
- apply(regions_kept s t hp top R out Reg H Al Span);intros b n a L C;exact(Keep b n a(or_introl L)C).
- split;[rewrite Name;exact Acc|split;[exact Low|]];apply(Y0C t top dir _ _ ks ns ord half).
exact(Y66 s t hp top dir _ _ _ _ ks ns ord half AT(proj1 Span)Dom Byte Table DirSep(fun _ V=>V)).
Qed.
End QaKe.

Module Qbf2.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou QdB.
Import QbaP Qs5 QFe QWF Qac QajD.
Import Qbb6.
Import Qbdk QMy QaKe QyA QvM QnS QpL.
Import QnP QNM Qar Q3T QaL QbaQ.
Import Q25 QzT Qe2 Qmx.
Theorem YcKR {F} X(origin s:state 64 F)hp dir registry R out parts records zones:
Yfd X origin s hp registry R out ->YiX s hp dir registry R X ->
YkA registry R records zones ->YcF s hp dir parts records zones ->
let kept:=fun rec r=>registry rec r /\records rec in
Yfd X origin s hp kept R out /\ YiX s hp dir kept R X /\YkA kept R records zones.
Proof.
intros((Group & Sep & Frozen) & Regions) (Name & Base & Accounts)Private(_ & _ & _ & _ & Index & Lists)kept.
assert(Sub:forall b n,Yuv kept R X b n ->Yuv registry R X b n).
{ intros b n[L|[L|(rec & r & (Row & Member) & Layout)]];[now left|right;now left|right;right;exists rec,r;auto]. }
split.
- split;[split|exact Regions].
+ destruct Group as(Each & Pair);split;[intros rec r(Row & _);exact(Each rec r Row)|intros rec r ptr q(Row & _) (Other & _);exact(Pair rec r ptr q Row Other)].
+ split;[|exact Frozen]. intros b n Xb;destruct(Sep b n Xb)as(Floor & Width & End & Ap & Rows).
split;[exact Floor|split;[exact Width|split;[exact End|split;[exact Ap|]]]];intros rec r(Row & _);exact(Rows rec r Row).
- split;[split;[exact Name|split;[exact Base|]]|].
+ destruct(YI1 s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
apply(Y0C _ _ _ _ _ ks ns ord half).
destruct AT as[(Ly & H & Empty & Min & K & Nn & O & End & S)|
(pos & next & S & Ready & Nx & Eq & Min & K & Nn & O & End & nodes & last & Ns & Last & Vals)].
* left;do 8(split;[assumption|]);intros b n B;exact(S b n(Sub b n B)).
* right;exists pos,next;split;[intros b n B;exact(S b n(Sub b n B))|].
do 8(split;[assumption|]).
destruct(YfP9 s hp dir parts records Index)as(nodes' & last' & N' & L' & Alloc).
destruct N' as(_ & N'),L' as(_ & L');rewrite(proj2 Ns)in N';injection N' as <-;rewrite(proj2 Last)in L';injection L' as <-.
exists nodes,last;split;[exact Ns|split;[exact Last|]].
intros i v I Tag Value;destruct(Vals i v I Tag Value)as(r & Row);exists r;exact(conj Row(Alloc i v I Tag Value)).
+ intros c k[List|(rec & r & (Row & _) & Seg)];apply(Private c k);[now left|right;exists rec,r;auto].
Qed.
End Qbf2.

Module Qbf3.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou QdB.
Import QbaP Qs5 QFe QWF Qac QajD.
Import Qbb6.
Import Qbdk QMy QaKe QyA QvM QnS QpL.
Import QnP QNM Qar Q3T QaL QbaQ.
Import Qbf2 QgC QzI QdJ Quo Qcd.
Theorem Yfl7 {F} X(s t:state 64 F)hp top dir out parts records zones more rs zs ad kind:
YBs X s dir out hp parts records zones ->YcF s hp dir parts records zones ->
YcF t top dir more rs zs ->YoA hp parts records zones more rs zs ->
aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->records ad ->
(forall a,w2n a+8<=w2n hp ->(forall p len,zones ad kind p len ->YS a 8 p len) ->memory t a=memory s a) ->
YBs X t dir out top more rs zs.
Proof.
intros(origin & rows & R & Before & AI & Private)Dir Final(_ & GrowRecords & GrowZones)Al Span Dom Byte Rec Keep.
destruct(YcKR X origin s hp dir rows R out parts records zones Before AI Private Dir)as(Group & (Name & Base & Accounts) & Apart).
set(registry:=fun rec r=>rows rec r /\records rec)in *.
destruct(YI1 s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
assert(Below:forall b n,Yuv registry R(fun _ _=>False)b n ->w2n b+n<=w2n hp).
{ intros b n[L|[[]|(rec & r & Member & Seg)]];[exact(proj2(proj2(proj1(proj2 Group)b n L)))|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_ & _ & (_ & Ready & _) & _ & _ & End).
destruct Seg as[S|(-> & ->)];[exact(proj2(proj2(YAV s hp r b n Ready S)))|exact End]. }
assert(NewApart:YkA registry R rs zs).
{ intros b n S;pose proof(Apart b n S)as(OldR & OldZ).
assert(B:w2n b+n<=w2n hp)by(apply Below;destruct S as[L|(p & r & M & T)];[now left|right;right;exists p,r;auto]).
split;[intros p P;destruct(GrowRecords p P);[apply OldR;assumption|right;lia]|intros p len P;destruct(GrowZones p len P);[apply OldZ;assumption|right;lia]]. }
refine(Yda6 X X origin s t hp top registry R out dir ks ns ord half more rs zs Group NewApart Name Base AT(proj1 Final)Al Span Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _ _ _).
- intros b len a Phys Cell;apply Keep;[specialize(Below b len Phys);unfold YA in Cell;lia|].
intros p size Zone;assert(Seg:YS p size b len).
{ destruct Phys as[Region|[[]|(rec & r & Member & [Table|(-> & ->)])]].
- exact(proj2(Apart b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- exact(proj2(Apart b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad kind p size(proj2 Member)Rec Zone)as A;unfold YS in *;lia. }
unfold YA in Cell;unfold YS in *;lia.
- intros b len a Seg Cell;apply Keep.
+ destruct(YT9 s hp dir _ _ ks ns ord half b len AT Seg)as(keys & nodes & order & pos & cap & Ly & End & _ & _ & _ & Piece).
pose proof(QzI.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold YA in Cell;lia.
+ intros p size Zone;pose proof(Yd7U s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold YA in Cell;unfold YS in *;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qbf3.

Module Qbf4.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou Qfb QdB.
Import QbSp QcrV Q3T.
Import Qak9 QcW7 QagK.
Lemma Yfl6 {F}(s:state 64 F)hp parts records zones ad k l a:
account_list_catalog s hp parts records zones ->records ad ->Yj s ad(Yvm k)=Word l ->
w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YS a 8 p len) ->
exists d n cap,YAE s l d hp n cap(Ywv k)(Yij a(memory s a)).
Proof.
intros Cat Rec Cell Old Away.
destruct(Yc5Z s(zones ad k)ad(Yvm k)(Ywv k)l hp
(catalog_lists _ _ _ _ _ Cat ad Rec k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Cat ad k p len Rec Z))
as(d & n & cap & Order & Before & Bound & (p & len & P & PL & PH) & (q & size & Q & QL & QH) & (Words & Used & Cap & Width & Span & Rest)).
exists d,n,cap;do 5(split;[assumption|]);intros x Own;change(x=a)in Own;subst x;split;[exact Old|split].
- destruct(Away q size Q);unfold outside_bytes;[left|right];lia.
- intros off In Eq;assert(Small:off<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia).
change(a=(l+n2w off)%w)in Eq;specialize(Away p len P);rewrite Eq in Away;unfold YS in Away;rewrite Yq in Away by(pose proof(w2n_lt d);lia);lia.
Qed.
Theorem Yfmp {F}kind(s t:state 64 F)hp tab parts records zones ad k l idx rv:
YcF s hp tab parts records zones ->records ad ->Yj s ad(Yvm k)=Word l ->Yatv kind=Ywv k ->
mapped s ->w2n hp<=w2n Yy ->eval s(Yala kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YS a 8 p len) ->memory t a=memory s a.
Proof.
intros(H & Name & Floor & Bounds & Index & Cat)Rec Slot W M Hi Arg Id V Run a Old Away.
destruct(Yfl6 s hp parts records zones ad k l a Cat Rec Slot Old Away)as(d & n & cap & Layout).
rewrite <- W in Layout;exact(Yejd kind s t l d hp n cap _ idx rv M H Hi Arg Id V Layout Run a eq_refl).
Qed.
Theorem Yfme {F}(s t:state 64 F)hp tab parts records zones ad l idx val rv:
YcF s hp tab parts records zones ->records ad ->Yj s ad 24=Word l ->mapped s ->w2n hp<=w2n Yy ->
Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(YawW,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad NonceList p len ->YS a 8 p len) ->memory t a=memory s a.
Proof.
intros(H & Name & Floor & Bounds & Index & Cat)Rec Slot M Hi Local Id V Run a Old Away.
destruct(Yfl6 s hp parts records zones ad NonceList l a Cat Rec Slot Old Away)as(d & n & cap & Layout).
exact(Ygr8 s t hp l idx val rv d n cap _ M H Hi Local Id V Layout Run a eq_refl).
Qed.
End Qbf4.

Module QbhZ.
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
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qar QY QaIK QaHs.
Import Qbf1 QaIL QvM.
Import QyA.
Import Qbdj.
Theorem YiBE {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh guestFn_bal_ensure_account)s ->
YBs X s acc out hp segments records zones ->YcF s hp acc segments records zones ->
Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b n,segments b n /\YA b n a) ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists top more rs zs,YBs X t acc out top more rs zs /\ YcF t top acc more rs zs /\
rs ptr /\YoA hp segments records zones more rs zs /\Y43 s t segments /\w2n hp<=w2n top.
Proof.
intros M Base Root(origin & rows & R & Inv & AI & Apart)Cat Key Fit QC Run.
destruct(YhbJ X origin s t hp rows R out acc key ptr Inv AI(path_mapped _ _ _ _ M Root)Key(YfAI s hp acc segments records zones key Cat QC)Fit Run)as(top & nextrows & Class & Le & Inc & Selected & Ig & Ag).
pose proof(proj2 Inv)as(_ & _ & _ & _ & _ & H & Al & Limit).
destruct(Ydl4 initial s t hp acc segments records zones key ptr M Base Root Cat Al Limit Key QC Fit Run)
as(stop & more & rs & zs & AS & Span & Rec & Ext & Agree & Growth & Private & Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_ & _ & _ & _ & _ & Ph & _);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
exists stop,more,rs,zs;split;[exists origin,nextrows,R|];repeat(split;[assumption|]).
exact(YeTo X origin s t hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart).
exact Le.
Qed.
End QbhZ.

Module Qa6O.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import Qc4 Qa4a Qagt Qa8e.
Import QbaN.
Import QaD8 QjG Qe4 Qc2 Qbd.
Import QgC.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import QbhZ QyA QnP QNM QpL Qar.
Lemma YcCE {F} X(s t:state 64 F)hp tab out parts records zones:
Yl t=Yl s ->YBs X s tab out hp parts records zones ->
YBs X t tab out hp parts records zones.
Proof.
intros Frame(origin & rows & R & Group & Accounts & Private);exists origin,rows,R.
split;[exact(YrS X origin s t hp rows R out Frame Group)|split;[|exact Private]].
change(YiX(Yl t)hp tab rows R X);rewrite Frame;exact Accounts.
Qed.
Theorem Yhbl {F}(start s t:state 64 F)q hp tab segments records zones key rv X out:
let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
YBs X s tab out hp segments records zones ->YcF s hp tab segments records zones ->
Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached QG.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\
Ya caller(strlit "ad")ptr /\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\rs ptr /\YoA hp segments records zones more rs zs /\YcF caller stop tab more rs zs /\YBs X caller tab out stop more rs zs.
Proof.
intros root M Base Enter Storage Dir Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs & b & ls & rt & val & mid & last & Args & Look & At & Call & Post & Tail & Exit & Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr & ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:YcF entry hp tab segments records zones)by(exact(Yty s entry hp tab segments records zones eq_refl Dir)).
destruct(YiBE X start entry mid hp out tab key ptr segments records zones M Base At
(YcCE X s entry hp tab out segments records zones eq_refl Storage)D eq_refl Fit Query Call)
as(stop & more & rs & zs & NextStorage & After & Member & Progress & Agree & Le).
pose proof NextStorage as(org & rr & regions & G & _).
pose proof(proj2 G)as(_ & _ & _ & _ & _ & H & Align & Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaS|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj(conj Le Hi)(conj Member(conj Progress(conj(Yty mid caller stop tab more rs zs eq_refl After)(YcCE X mid caller stop tab out more rs zs eq_refl NextStorage)))))).
Qed.
End Qa6O.

Module Qbf5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbP QdK QaS Qhp.
Import QhU QagK Q9d.
Definition Yd73:=map strlit["memcpy";"lst_push";"lst_upsert_idx"].
Definition YfmG:=fold_left Yp4 Yd73 YK9.
Lemma Yfmo {F}kind:@Y5i YEs F(Y17 kind).
Proof.
refine(Yp8 _ Y6U YfmG _ _ _).
- exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)Yd73 YK9 YaMd).
- destruct kind;vm_compute;reflexivity.
Qed.
Lemma Yfmd {F}:@Y5i YEs F YawW.
Proof.
refine(Yp8 _ Y6U YfmG _ _ _).
- exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)Yd73 YK9 YaMd).
- vm_compute;reflexivity.
Qed.
End Qbf5.

Module Qa9v.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG QaZY Qab QbT Qc2 QdB QcJ Qe4.
Definition account_row_pair kind k:=(kind=BalanceRow /\k=BalanceList) \/(kind=CodeRow /\k=CodeList).
Import QgC.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:
account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
exists l,eval s(Yala kind)=Some(ValWord l) /\Yj s ptr(Yvm k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & mid & last & Args & Rest).
change(extra.OPT_MMAP(eval s)[Yala kind;Const(n2w(Yatv kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Yala kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(Yhm _ _ _ E)as(l & ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YJV s _ _ l E)as(p & P & Cell);unfold Ya in P;rewrite Ad in P;injection P as <-;exact Cell.
Qed.
Import Qbf3 Qbf4 Qa6O Qbf5 QyA QnP QhU.
Theorem Yhbh {F}kind k(start s t:state 64 F)hp tab segments records zones key idx rv X out:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh(Ybyg kind))s ->
YBs X s tab out hp segments records zones ->YcF s hp tab segments records zones ->
Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yh(Ybyg kind),s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more rs zs /\YcF t stop tab more rs zs /\YBs X t tab out stop more rs zs.
Proof.
intros Pair M Base At Storage Dir Key Query Fit I V Run.
assert(Body:Yh(Ybyg kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y17 kind))by(destruct Pair as[(-> & _)|(-> & _)];reflexivity).
rewrite Body in At,Run.
destruct(Yhbl start s t(Y17 kind)hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next & SLayout).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l & Arg & Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> & _)|(-> & _)].
- destruct V as(w & Val & Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c & len & C & L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(Yegw kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop & more & fresh & Room & Second & End).
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(Yfmo kind caller last _ Ms(ex_intro _ mid(conj(proj1 Next)Align))Tail Logic.I)as(h & PH & AH).
assert(P:Yo last stop)by exact(proj1 End);unfold Yo in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof(Yfl7 X caller last mid stop tab out seg rs zs more rs fresh ptr k SLayout Next End Second AH Room Dom Byte Member
(Yfmp kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)Ms(proj2 Grow)Arg Id Values Tail))as After.
exists stop,more,rs,fresh;split;[lia|split;[eapply YbFM;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(Yty last t stop tab more rs fresh Exit End)|exact(YcCE X last t stop tab out more rs fresh Exit After)].
Qed.
End Qa9v.

Module Qbh0.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG QaZY Qab QbT Qc2 QdB QcJ Qe4.
Import Qbd Q9d QaM.
Import QgC.
Import Qbf3 Qbf4 Qa6O Qbf5 QyA QnP QhU.
Theorem YlmQ {F}(start s t:state 64 F)hp tab segments records zones key idx val rv X out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_nonce_change)s ->
YBs X s tab out hp segments records zones ->YcF s hp tab segments records zones ->
Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more rs zs /\YcF t stop tab more rs zs /\YBs X t tab out stop more rs zs.
Proof.
intros M Base At Storage Dir Key Query Fit I V Run.
destruct(Yhbl start s t _ hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next & SLayout).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & Read & Rest & ->);destruct(Yhm _ _ _ Read)as(l & ->).
destruct(YJV caller _ _ l Read)as(p & P & Cell);unfold Ya in P;rewrite Ad in P;injection P as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in * end.
assert(Same:Yl scan=Yl caller)by reflexivity.
assert(D:YcF scan mid tab seg rs zs)by(exact(Yty caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx /\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(Yegv scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest)
as(stop & more & fresh & Room & Second & End).
pose proof(YcCE X caller scan mid tab out seg rs zs Same SLayout)as Ss.
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(Yfmd scan u _ Ms(ex_intro _ mid(conj(proj1 D)Align))Rest Logic.I)as(h & PH & AH).
assert(P:Yo u stop)by exact(proj1 End);unfold Yo in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
pose proof(Yfl7 X scan u mid stop tab out seg rs zs more rs fresh ptr NonceList Ss D End Second AH Room Dom Byte Member
(Yfme scan u mid tab seg rs zs ptr l idx val rv D Member Cell Ms(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest))as After.
assert(Frame:Yl t=Yl u)by(rewrite Exit;reflexivity).
exists stop,more,rs,fresh;split;[lia|split;[eapply YbFM;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(Yty u t stop tab more rs fresh Frame End)|exact(YcCE X u t stop tab out more rs fresh Frame After)].
Qed.
End Qbh0.

Module Qbh1.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou QdB.
Import QbaP Qs5 QFe QWF Qac QajD.
Import Qbb6.
Import Qbdk QMy QaKe QyA QvM QnS QpL.
Import QnP QNM Qar Q3T QaL QbaQ.
Theorem Yhvd {F} X(origin s t:state 64 F)hp dir registry R out parts records zones k key idx rv:
Yfd X origin s hp registry R out ->YiX s hp dir registry R X ->
YkA registry R records zones ->(forall rec r,registry rec r ->records rec) ->
mapped s ->YcF s hp dir parts records zones ->Ya s(strlit "addr")key ->
Ya s(strlit "which")(n2w(Yvm k)) ->Ya s(strlit "esz")(n2w(Ywv k)) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
YcF t hp dir parts records zones /\YBs X t dir out hp parts records zones.
Proof.
intros Group(Name & Base & Accounts)Private Back M Dir Key Off Width Id Run.
pose proof(YcKT s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run)as Final.
split;[exact Final|].
destruct(YI1 s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & H & Al & Lim).
refine(Yda6 X X origin s t hp hp registry R out dir ks ns ord half parts records zones Group Private Name Base AT(proj1 Final)Al ltac:(lia)Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _(proj1(proj2(proj1 Group)))_).
- intros b len a Phys Cell;apply(Yd7L s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
assert(Seg:YS p size b len).
{ destruct Phys as[Region|[[]|(rec & r & Member & [Table|(-> & ->)])]].
- exact(proj2(Private b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- exact(proj2(Private b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad k p size(Back rec r Member)Rec Zone)as A.
unfold YS in *;lia. }
unfold YA in Cell;unfold YS in *;lia.
- intros b len a Seg Cell;apply(Yd7L s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
pose proof(Yd7U s hp dir _ _ ks ns ord half parts records zones b len ad k p size AT Seg Dir Rec Zone)as Away.
unfold YA in Cell;unfold YS in *;lia.
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qbh1.

Module Qbh2.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou QdB.
Import QbaP Qs5 QFe QWF Qac QajD.
Import Qbb6.
Import Qbdk QMy QaKe QyA QvM QnS QpL.
Import QnP QNM Qar Q3T QaL QbaQ.
Import Qbh1 Qbf2.
Theorem Yd7M {F} X(s t:state 64 F)hp dir out parts records zones k key idx rv:
YBs X s dir out hp parts records zones ->mapped s ->YcF s hp dir parts records zones ->
Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yvm k)) ->
Ya s(strlit "esz")(n2w(Ywv k)) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
YcF t hp dir parts records zones /\YBs X t dir out hp parts records zones.
Proof.
intros(origin & rows & R & Group & Accounts & Private)M Dir K O W I Run.
destruct(YcKR X origin s hp dir rows R out parts records zones Group Accounts Private Dir)as(G & A & P).
exact(Yhvd X origin s t hp dir(fun rec r=>rows rec r /\records rec)R out parts records zones k key idx rv G A P(fun rec r E=>proj2 E)M Dir K O W I Run).
Qed.
End Qbh2.

Module QaIp.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG QaZY Qab QbT Qc2 QdB QcJ Qe4.
Import QbaQ QbfS QbfT QgC Qaqp Qaf QbJ QaiP QbaO.
Import Qa9v Qbh0 Qbh2 QyA QnP.
Theorem YhcT {F}(start before s t:state 64 F)cmd hp tab segments records zones rv X out:
List.In cmd YYT ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk before ->
reached Ybk before cmd s ->YBs X s tab out hp segments records zones ->YcF s hp tab segments records zones ->
(forall key,Ya s(strlit "addr")key ->(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) /\w2n key+20<=dimword 64) ->
evaluate(cmd,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more rs zs /\YcF t stop tab more rs zs /\YBs X t tab out stop more rs zs.
Proof.
intros Choices M Base Start At Storage Dir Query Run.
pose proof(YN _ _(proj1 M)_ _ Start)as C;pose proof(Yn _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(Ya1e before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(Yhbh BalanceRow BalanceList start s t hp tab segments records zones key idx rv X out(or_introl(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(Ya1g before s C At)as(key & idx & v & K & I & V);destruct(Query key K)as(Q & Fit).
exact(YlmQ start s t hp tab segments records zones key idx v rv X out M Base Enter Storage Dir K Q Fit I V Run).
- destruct(Ya1f before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(Yhbh CodeRow CodeList start s t hp tab segments records zones key idx rv X out(or_intror(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(Ya1h before s C At)as(key & idx & K & I).
destruct(Ydga before s C At)as(off & width & Shape & O & W).
pose proof Storage as(org & rr & reg & Group & _);pose proof(proj2 Group)as(_ & _ & _ & _ & _ & H & Al & High).
exists hp,segments,records,zones;split;[lia|split;[apply Y0Z|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(Yd7M X s t hp tab out segments records zones BalanceList key idx rv)|apply(Yd7M X s t hp tab out segments records zones NonceList key idx rv)|apply(Yd7M X s t hp tab out segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End QaIp.

Module QcXL.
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
Import QaAP QAh QaT Qa9 QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import QaO Qbm Qbf QaR Qazl.
Theorem YhvG {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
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
forall spec,List.In spec tx_rows ->forall h r,Yo u h ->Ybb u h r ->Yj u tx(record_offset spec)=Word(Yv r) ->
forall top q,Yo z top ->Ybb z top q ->Yj z tx(record_offset spec)=Word(Yv q) ->q=r.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
intros spec Member h r Ph R Slot top q Pt Q SlotT.
destruct(Ybg u tx _ _ spec T Member)as(xs & row & ys & Eq & Bind & W & Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ident:r=row)by(apply(Ya6 u h hp r row R(proj1(proj1 G row InR)));pose proof(proj2 Bind)as Fd;change(Yj u tx(record_offset spec)=Word(Yv row))in Fd;congruence).
subst row.
pose proof Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit0 & Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(Yale u tx hp old fresh _ parts records zones T G Sep Key))as(stop & more & rs & zs & Grow & Step & End & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Yki u z hp stop _ _ G(proj1 Grow)Dom Byte(fun item base size a I S=>Keep base size a(Sep item I base size S)))as Final.
apply(Ya6 z top stop q r Q(proj1(proj1 Final r InR))).
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in Member;repeat destruct Member as[<-|Member];cbn;try lia;contradiction).
assert(Fd:Yj z tx(record_offset spec)=Yj u tx(record_offset spec)).
{ unfold Yj;apply(Keep tx 72);[exact(proj1(proj2 Regions))|].
unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
congruence.
Qed.
End QcXL.

Module QaHt.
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
Theorem YeiE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in
(exists holder tab key,YDl s transaction_code holder tab key) ->mapped s ->
YZ s bs tx msg fence first owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
YnK s t tx /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros base owns Entry M Tables Run.
pose proof(Ypw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct Entry as(holder & tab & key & Owner & _ & Field & T & K & V).
change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord holder))in Owner;rewrite Ts in Owner;injection Owner as <-.
set(spec:=Build_record_table 40 52 56 8).
assert(InSpec:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec Fresh InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
change(Yj s tx 40=Word tab)in Field;change(Yj s tx 40=Word(Yv q))in Slot;rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(YjU s t hp q key(n2w 1)rv Ready H Max M T K V Run b len a L W Hi(proj1(YeZ _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybg s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(Yj s tx 16=Word(Yv r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
pose proof(Ya84 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp spec peer q r R H InSpec InP ltac:(discriminate)Slot Ready Other Good)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:YV r(Yv r)88)by(left;auto).
destruct(Ycu s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold Yj;eapply(YjU s t hp q key(n2w 1)rv Ready H Max M T K V Run(Yv r)88 _ Low Len Hi(proj1(YeZ _ _)Apart _ _ Seg)).
unfold YA;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaHt.

Module Qaz4.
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
Theorem Yh5i {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros base owns key M Sk(Before & After)Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->
registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(YaQY u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B);intros a _;now rewrite Mem. }
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YaQY s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(Yq8 u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yv q)).
{ change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,Yct key(record_key_size spec)a ->exists b len,Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(YgRj en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yv q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val Ev)as Done.
pose proof(Yq8 fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Qaz4.

Module QarM.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Theorem YaM6 {F}(s t:state 64 F)hp tx key r rv:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 40(Yv r) ->Ybb s hp r ->
(forall b n,YV r b n ->YS key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
forall b n a,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YS b n key 52 ->
(forall c k,YV r c k ->YS b n c k) ->YA b n a ->memory t a=memory s a.
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain & Slot)Ready Sep Run.
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- pose proof(f_equal snd Same:globals t=globals s)as Gl;split;[exists hp;split;[unfold Yo;now rewrite Gl|auto with *]|split;[now rewrite Gl|]];intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yaj u tx 40(Yv r)).
{ split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(YkP u mid 40 "k" tx(Yv r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)
as(en & fin & ret & Tab & Key & Val & Entry & Ev & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(P:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;change(Yo u hp);unfold Yo;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Row:Ybb en hp r).
{ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ylh s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YA in Cell;unfold YS in Sep;lia. }
pose proof(f_equal snd Final:globals t=globals mid)as GT.
pose proof(f_equal(@globals 64 F)Exit:globals mid=globals fin)as GM.
pose proof(f_equal(@globals 64 F)Entry:globals en=globals u)as GE.
destruct(YF6(w2n hp)en fin _ Me(ex_intro _ hp(conj P(conj(N.le_refl _)Hi)))Ev Logic.I)as(top & Pt & Span).
destruct(YYJ en fin _ Me(ex_intro _ hp(conj P Al))Ev Logic.I)as(h & Ph & Ah).
rewrite Pt in Ph;injection Ph as <-.
split;[exists top;split;[unfold Yo;now rewrite GT,GM|auto]|split].
+ rewrite GT,GM;transitivity(FLOOKUP(globals en)(strlit "bal_accounts"));[exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Ev)|now rewrite GE,G].
+ intros b n a Low Width End Away Apart Cell;rewrite E,Z.
transitivity(memory en a);[|rewrite A;apply Write;unfold YA in Cell;unfold YS in Away;lia].
apply(YjU en fin hp r key(n2w 1)ret Row P Hi Me Tab Key Val Ev b n a Low Width End);[|exact Cell].
apply(proj1(YeZ(fun c k=>c=b /\k=n)r));[intros c k x len[-> ->]In;exact(Apart x len In)|auto].
Qed.
End QarM.

Module QaAQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qim QnP QpL QnS QNM QUC Qi4 QanY Qad Qh6 Qe2 Qae Qaq QaL Qar Qxe QvM QyA QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaKe QaC3 QdJ QiI Qc4 QaG QQ QaAB Qes Qix.
Definition YabI {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=
Yf85 rows R(fun _ _=>False)dir ks ns ord half b len \/Yea s hp dir parts records zones b len.
End QaAQ.

Module QaBl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qim QnP QpL QnS QNM QUC Qi4 QanY Qad Qh6 Qe2 Qae Qaq QaL Qar Qxe QvM QyA QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaKe QaC3 QdJ QiI Qc4 QaG QQ QaAB Qes Qix.
Import QaAQ QMy Qcd.
Lemma Yalx {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out:
Yfd X origin s hp rows R out ->accounts_at s hp dir(Yuv rows R X)(YE3 rows)ks ns ord half ->
YcF s hp dir parts records zones ->
forall b len,YabI s hp dir rows R ks ns ord half parts records zones b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros Group AT Dir b len[[Region|Table]|Piece];[| |exact(YmL s hp dir parts records zones Dir b len Piece)].
- destruct Region as[L|[[]|(rec & r & Member & Seg)]];[exact(proj1(proj2 Group)b len L)|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_ & _ & (_ & Ready & _) & _ & Low & End).
destruct Seg as[S|(-> & ->)];[exact(YAV s hp r b len Ready S)|lia].
- destruct(YT9 s hp dir _ _ ks ns ord half b len AT Table)as(ks' & ns' & ord' & pos & cap & Ly & End & Min & _ & _ & Seg).
pose proof(QzI.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
destruct Dir as(_ & _ & Floor & _);destruct Ly as((Tn & No & _) & Tk & Kn & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem YgQA {F} X(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=YabI s hp dir rows R ks ns ord half parts records zones in
Yfd X origin s hp rows R out ->YkA rows R records zones ->
YcF s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(Yuv rows R X)(YE3 rows)ks ns ord half ->
(exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy) ->Yb0 keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YdB t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YBs X t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top & H & Al & Span)Keep Dom Byte Name Tables.
assert(Done:YcF t top dir parts records zones).
{ refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(YgQu t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns X out top parts records zones Tables Done).
refine(Yda6 X X origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(proj1(proj2(proj1 Inv))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End QaBl.

Module QaEb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qim QnP QpL QnS QNM QUC Qi4 QanY Qad Qh6 Qe2 Qae Qaq QaL Qar Qxe QvM QyA QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaKe QaC3 QdJ QiI Qc4 QaG QQ QaAB Qes Qix.
Import QaAQ QMy Qcd.
Import Qd2 QAQ.
Lemma Y2o {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out p size:
Yfd X origin s hp rows R out ->accounts_at s hp dir(Yuv rows R X)(YE3 rows)ks ns ord half ->
YcF s hp dir parts records zones ->X p size ->Ycr parts records zones p size ->
forall b len,YabI s hp dir rows R ks ns ord half parts records zones b len ->YS b len p size.
Proof.
intros Group AT Dir Xp(Cover & Rec & Zones)b len[[Region|Table]|Piece].
- destruct(proj1(proj2(proj1 Group))p size Xp)as(_ & _ & _ & Lists & Rows).
destruct Region as[L|[[]|(ad & r & Member & Seg)]].
+ destruct(Lists b len L);unfold YS;auto.
+ destruct(Rows ad r Member)as(S & A);destruct Seg as[T|(-> & ->)];[specialize(S b len T)|];unfold YS in *;tauto.
- exact(YIf s hp dir _ _ _ b len p size(Y0C _ _ _ _ _ ks ns ord half AT)
(YT9 s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Xp))).
- exact(YA7 s hp dir parts records zones p size(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rec Zones b len Piece).
Qed.
End QaEb.

Module QaKC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qim QnP QpL QnS QNM QUC Qi4 QanY Qad Qh6 Qe2 Qae Qaq QaL Qar Qxe QvM QyA QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaKe QaC3 QdJ QiI Qc4 QaG QQ QaAB Qes Qix.
Import QaAQ QMy Qcd.
Import QaBl.
Definition Yblt(hp top:word 64)(X Y:word 64->N->Prop):=
forall b len,Y b len ->X b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n top).
Theorem Yc42 {F} X(Y:word 64->N->Prop)(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=YabI s hp dir rows R ks ns ord half parts records zones in
Yfd X origin s hp rows R out ->YkA rows R records zones ->
YcF s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(Yuv rows R X)(YE3 rows)ks ns ord half ->
(exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy) ->Yb0 keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall top,Yo t top ->Yblt hp top X Y) ->
YdB t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YBs Y t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top & H & Al & Span)Keep Dom Byte Name Tables Ext.
assert(Growth:forall b len,Y b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n top /\(X b len \/w2n hp<=w2n b)).
{ intros b len S;destruct(Ext top H b len S)as[Old|(Fresh & L & W & E)];[|exact(conj L(conj W(conj E(or_intror Fresh))))].
destruct(proj1(proj2(proj1 Inv))b len Old)as(L & W & E & _);split;[exact L|split;[exact W|split;[lia|now left]]]. }
assert(Done:YcF t top dir parts records zones).
{ refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(YgQu t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y out top parts records zones Tables Done).
refine(Yda6 X Y origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(Growth b len P)as(L & W & End & Case);split;[exact L|split;[exact W|split;[exact End|]]];destruct Case as[Old|Fresh];cycle 1.
+ split.
* intros c k Slice;pose proof(Yalx X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl(or_introl Slice))));unfold YS;lia.
* intros rec r Row;split.
-- intros c k Seg;assert(V:Yuv rows R(fun _ _=>False)c k)by(right;right;exists rec,r;auto).
pose proof(Yalx X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl V)));unfold YS;lia.
-- assert(V:Yuv rows R(fun _ _=>False)rec 24)by(right;right;exists rec,r;auto).
pose proof(Yalx X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir rec 24(or_introl(or_introl V)));unfold YS;lia.
+ exact(proj2(proj2(proj2(proj1(proj2(proj1 Inv))b len Old)))).
- apply Y6C;intros b len[Slice|[Yb|Row]]c k Seg;pose proof(Ya1L s hp dir _ _ ks ns ord half Base AT c k Seg)as(L & W & E & Sep).
+ exact(Sep b len(or_introl Slice)).
+ destruct(Growth b len Yb)as(_ & _ & _ & [Old|New]);[exact(Sep b len(or_intror(or_introl Old)))|unfold YS;lia].
+ exact(Sep b len(or_intror(or_intror Row))).
Qed.
End QaKC.

Module QdpT.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import QbSH QbW Qcb QalO Qa4.
Theorem Yh5k {F}(s t:state 64 F)hp top tx key r q rv owns:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 40(Yv r) ->
Yay s hp r ->Yay t top q ->Yv q=Yv r ->
Yat owns r ->(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall a,Yct key(Yas r)a ->exists b n,owns b n /\YA b n a) ->
w2n key+Yas r<=dimword 64 ->(forall b n,YV r b n ->YS key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain & Slot)Ready FinalReady Same Away Bounds Query KeyFit Sep Run.
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- left;apply(Ya6 s top hp q r);[|exact(YaO _ _ _ Ready)|exact Same].
apply YaO;exact(Ycwe t s(eq_sym(f_equal fst Data))(eq_sym Dom)(eq_sym Byte)top q FinalReady).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yaj u tx 40(Yv r)).
{ split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(YkP u mid 40 "k" tx(Yv r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)
as(en & fin & ret & Tab & Key & Val & Entry & Ev & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(P:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;change(Yo u hp);unfold Yo;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
assert(R:Yay en hp r).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YA in Cell;unfold YS in Sep;lia. }
assert(Q:Yay fin top q).
{ change(Yay(Yl fin)top q);rewrite <-Exit;change(Yay mid top q).
exact(Ycwe t mid(eq_sym(f_equal fst Final))(eq_sym Dom)(eq_sym Byte)top q FinalReady). }
exact(YdWH en fin hp top r q owns key(n2w 1)ret R Q Same Away Bounds Query KeyFit P Al Hi Me Tab Key Val Ev).
Qed.
End QdpT.

Module QaPV.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaEb QaAQ Qix QyA QnS QpL QnP Qd2.
Import QaKC.
Theorem Yeiz {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop)out:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,Yo s hp ->Ybb s hp r ->Yj s tx 40=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,Yo s hp ->Yo t top ->Yblt hp top X Y) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs Y t dir out).
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Run Ext.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Plain.
pose proof(Yh5i s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Sk Order Early Plain Run)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,YV q p size ->YS key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qf8.active_key_region)S)as Ap.
unfold YS in *;lia. }
destruct(YaM6 s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Accounts as(_ & Base & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
refine(Yc42 X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Base M AT Top _ Dom Byte KeptName Next(fun top T=>Ext hp top H T)).
intros p len a Phys Cell;destruct(Yalx X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones out key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End QaPV.

Module Q6F.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaEb QaAQ Qix QyA QnS QpL QnP Qd2.
Import QaKC.
Import Qc9 QdpT QbW QVJ Qa4 Qcb QaPV.
Definition Ygy {F}(s t:state 64 F)(X:word 64->N->Prop)b len:=
X b len \/(88<=w2n b /\24<=len /\(forall hp,Yo s hp ->w2n hp<=w2n b) /\forall top,Yo t top ->w2n b+len<=w2n top).
Lemma YaJH {F}(s t:state 64 F)hp top X:
Yo s hp ->Yo t top ->Yblt hp top X(Ygy s t X).
Proof. intros H T b len[Old|(L & W & From & End)];[now left|right;exact(conj(From hp H)(conj L(conj W(End top T))))]. Qed.

Lemma YaYH {F}(s t:state 64 F)hp top X r q:
Yo s hp ->Yo t top ->Yay t top q ->Yv q=Yv r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->(forall b len,YV r b len ->X b len) ->
forall b len,YV q b len ->Ygy s t X b len.
Proof.
intros H T(Base & W & Wide & Live)Addr[->|Low]Cover b len Seg;[left;now apply Cover|].
pose proof(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
destruct Live as(Min' & Ak & An & Ao & E & Shape).
assert(L:exists pos,YdP t(Yv q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yas q)(table_stride q)(YcT(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
assert(Header:b=Yv q /\len=88 \/w2n hp<=w2n b).
{ destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[left;apply Cover;left;auto|right].
split;[exact Lb|split;[exact Min|split]];intros p P;unfold Yo in H,T,P;[rewrite H in P|rewrite T in P];injection P as <-;assumption.
Qed.

Theorem Yh5j {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in let Y:=Ygy s t X in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,Yo s hp ->Ybb s hp r ->Yj s tx 40=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs Y t dir out) /\
forall top q,Yo t top ->Ybb t top q ->Yj t tx 40=Word(Yv q) ->forall b len,YV q b len ->Y b len.
Proof.
intros owns key Y M Sk Order Early Xkey Cover Initial Run.
pose proof(Yeiz s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y out M Sk Order Early Xkey Cover Initial Run(fun hp top=>YaJH s t hp top X))as Next.
split;[exact Next|].
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Rest).
destruct Next as(RuntimeT & h & ps & rs & zs & os & fs & index & PH & Dt & Bt & Tt & Gt & StrongT & RestT).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec T Member)as(xs & r & ys & Eq & Slot & W & Str).
destruct(Ybg t tx _ _ spec Tt Member)as(xst & final & yst & Eqt & SlotT & Wt & Strt).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(InT:List.In final(os++fs))by(apply in_or_app;right;rewrite Eqt;apply in_elt).
assert(R:Yay s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(Rt:Yay t h final)by(apply StrongT;[exact InT|right;exists 40;split;[cbn;tauto|exact(proj2 SlotT)]]).
destruct Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Row:=YaO s hp r R).
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,YV r p size ->YS key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qf8.active_key_region)S)as Ap.
unfold YS in *;lia. }
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
destruct(YaM6 s t hp tx key r rv M H A Max Sk ltac:(lia)Fit Ts Slot Row Safe Run)as(_ & _ & Keep).
assert(WordFrame:Yj t tx 40=Yj s tx 40).
{ unfold Yj;apply(Keep tx 72).
- pose proof(Bounds tx 72(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))));lia.
- lia.
- lia.
- unfold YS;lia.
- intros p len Seg;exact(Apart tx 72 p len(or_intror(conj eq_refl eq_refl))Seg).
- unfold YA;rewrite Yq by lia;lia. }
assert(Adr:Yv final=Yv r)by(pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yj s tx 40=Word(Yv r))in S0;change(Yj t tx 40=Word(Yv final))in S1;congruence).
set(regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Query:forall a,Yct key(Yas r)a ->exists b n,regular b n /\YA b n a).
{ intros a(j & J & ->);change(Yas r=52)in W;rewrite W in J;exists key,64;split;[apply Qf8.active_key_region|].
unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(Al:aligned 3 key)by(apply aligned_align);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
assert(KeyFit:w2n key+Yas r<=dimword 64)by(change(Yas r=52)in W;rewrite W;lia).
pose proof(Yh5k s t hp h tx key r final rv regular M H A Max Sk ltac:(lia)Fit Ts Slot R Rt Adr Apart
(fun b len O=>Bounds b len(or_introl(or_introl O)))Query KeyFit Safe Run)as Origin.
intros top q Qt QR QS.
assert(Id:q=final)by(apply(Ya6 t top h q final QR(YaO t h final Rt));pose proof(proj2 SlotT)as Fd;change(Yj t tx 40=Word(Yv final))in Fd;congruence).
subst q;exact(YaYH s t hp h X r final H PH Rt Adr Origin(Cover hp r H Row(proj2 Slot))).
Qed.
End Q6F.

Module Q8q.
Import Base Classical.
Import words.
Import panSem.
Import QacD Qes Qix QyA Qad QaL Qaq QF9 QaG Qbf Qe0 Qa4 Qar QbW.
Open Scope N_scope.

Definition YdvA {F}(s:state 64 F)(dir buf packet b:word 64)(n:N):=
88<=w2n b /\24<=n /\(forall hp,Yo s hp ->w2n b+n<=w2n hp) /\
YS b n packet 96 /\(w2n b+n<=w2n dir \/w2n buf<=w2n b).




Lemma YiMp {F}(s:state 64 F)hp dir buf packet r b n:
Yo s hp ->Ybb s hp r ->w2n buf<=w2n(Yv r) ->
YV r b n ->YS b n packet 96 ->YdvA s dir buf packet b n.
Proof.
intros H Ready Low Piece Away;pose proof(YqX s hp r b n Ready Piece)as Floor.
destruct Ready as(Base & Width & Wide & Live);pose proof(Ycu s hp _ _ _ _ Live Base Wide b n Piece)as(L & Size & End).
assert(High:w2n buf<=w2n b)by lia;unfold YdvA;refine(conj L(conj Size(conj _(conj Away(or_intror High))))).
intros top P;unfold Yo in H,P;rewrite H in P;injection P as <-;exact End.
Qed.







Lemma YiMl {F}(s:state 64 F)dir buf packet floor scratch:
112<=floor ->floor<=w2n dir ->floor<=w2n packet ->
88<=w2n scratch ->w2n scratch+52<=floor ->
88<=w2n buf ->w2n buf+64<=w2n packet ->
(forall hp,Yo s hp ->w2n packet<=w2n hp) ->
let X:=YdvA s dir buf packet in
X(n2w 88)(floor-88) /\X scratch 52 /\X buf 64.
Proof.
intros Low Dir End Slo Shi Blo Bhi Fits X.
assert(Before:forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
(w2n b+n<=w2n dir \/w2n buf<=w2n b) ->X b n).
{ intros b n L Size Bound Side;refine(conj L(conj Size(conj _(conj(or_introl Bound)Side)))).
intros hp H;specialize(Fits hp H);lia. }
split;[|split];apply Before;change(w2n(n2w 88:word 64))with 88;try lia;try(left;lia);right;lia.
Qed.
End Q8q.

Module QakE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem.
Import QacD QaPa QaZ0 Q8q QyA Qix Qes Qc4 Qd2 QvM QaL Qaq QzT QMy QAQ QnS Qim Qx1 Qad QNM Qar QbI QmA Qae QnP Qakc.
Open Scope N_scope.

Definition YgHw {F}(s:state 64 F)hp dir b n:=
exists P vals,YYY s hp dir P vals /\Ywc P b n.

Theorem Yj9u {F}(s:state 64 F)prior(X:word 64->N->Prop)buf lo slabfloor packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes:
96<=bytes ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YatM prior buf lo slabfloor s ->88<=w2n packet ->w2n slabfloor<=w2n packet ->
(forall hp,Yo s hp ->w2n packet+96<=w2n hp) ->
(forall hp,Yo s hp ->forall b n,X b n ->
88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\YS b n packet 96 /\
((w2n b+n<=w2n lo \/w2n slabfloor<=w2n b) \/YgHw s hp dir b n)) ->
YdB s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YBs X s dir packet).
Proof.
intros Width(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H1 & I & J & K & L & M & N1 & O & P & Q & Heat & IX).
intros(heap & acc & ks & ns & ord & half & ix & H & Al & FH & Lim & XB & GA & Base & AT & ASpan & GI & W & Ready & ISpan & Sep)Low Next Room Cover.
assert(Inv:Yfd X s s heap YXt(YaXx packet)packet).
{ apply(YdtA X s heap packet H Al Lim Low(Room heap H)).
intros b n Xb;destruct(Cover heap H b n Xb)as(LowB & Wide & EndB & Disj & _);auto. }
assert(Same:hp=heap)by(unfold Yo in A,H;rewrite H in A;now injection A). subst hp.
pose proof(proj1(proj2 B))as Dir.
assert(DA:dir=acc)by(rewrite GA in Dir;now injection Dir). subst dir.
split;[exact Runtime|exists heap,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]). split;[split;[exact Heat|]|exact IX].
exists s,YXt,(YaXx packet);split;[exact Inv|split].
- split;[exact GA|split;[exact Base|]].
apply(Y0C _ _ _ _ _ ks ns ord half).
apply(Y66 s s heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |intros v V;exact V].
apply Y6C;intros b n Owned c k Seg;destruct(ASpan c k Seg)as(LeftBound & U).
destruct Owned as[(-> & ->)|[Xb|(rec & r & [] & _)]].
+ unfold YS;lia.
+ destruct(Cover heap H b n Xb)as(_ & _ & _ & _ & [[Old|New]|Physical]);try(unfold YS;lia).
destruct Physical as(P0 & vals & Account & base & size & Part & LB & UB).
pose proof(YIf s heap acc P0 vals _ c k base size Account(YT9 s heap acc _ _ ks ns ord half c k AT Seg)Part)as Away;unfold YS in *;lia.
- intros c k[(-> & ->)|(p & r & [] & _)].
destruct Heat as((_ & RA & ZA) & Warm).
split.
+ intros ad R. specialize(RA ad R). unfold YS in *;lia.
+ intros b len(ad & j & R & Z). specialize(ZA ad j b len R Z). unfold YS in *;lia.
Qed.
End QakE.

Module Q4N.
Import Base Classical.
Import words.
Import panSem.
Import QakE Q8q QacD Qes Qix QyA Qc4 QaG Qbf QaO QaR QbI QaT Qa9 Qbm QbW Qad QaL Qaq Qe0 Qa4 Qar QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Open Scope N_scope.

Definition YXz {F}(s:state 64 F)dir buf packet b len:=
YdvA s dir buf packet b len \/
(88<=w2n b /\24<=len /\YS b len packet 96 /\
forall hp,Yo s hp ->w2n b+len<=w2n hp /\YgHw s hp dir b len).

Lemma Yk4H {F}(s:state 64 F)prior buf dir packet bs pl rows count bo arr tx log cell floor msg fence first owns bytes:
96<=bytes ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YatM prior buf dir buf s ->88<=w2n packet ->w2n buf<=w2n packet ->(forall hp,Yo s hp ->w2n packet+96<=w2n hp) ->
YdB s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns
(YBs(YXz s dir buf packet)s dir packet).
Proof.
intros W T S L G Fit;apply(Yj9u s prior _ buf dir buf packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes W T S L G Fit).
intros hp H b n[(Base & Size & End & Apart & Slab)|(Base & Size & Apart & Ready)].
- exact(conj Base(conj Size(conj(End hp H)(conj Apart(or_introl Slab))))).
- destruct(Ready hp H)as(End & P);exact(conj Base(conj Size(conj End(conj Apart(or_intror P))))).
Qed.

Import finite_map.
Import Qbb Qbn QbM Qcb.
Theorem YfYO {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec(block:bool):
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->List.In spec(if block then block_rows++[YaC]else tx_rows) ->
Yo s hp ->Ybb s hp row ->Yj s(if block then bs else tx)(record_offset spec)=Word(Yv row) ->
forall b len,YV row b len ->YXz s dir buf packet b len.
Proof.
intros(Runtime & h & parts & records & zones & old & fresh & ix & H & Directory & B & T & Group & Strong & Sep & Rest)P Width Member Hp Ready Field b len Piece.
assert(Find:exists q,List.In q(old++fresh) /\Yj s(if block then bs else tx)(record_offset spec)=Word(Yv q)).
{ destruct block;cbn in Member |- *;[destruct(Ybg s bs _ _ spec B Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybg s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q & InQ & Fd).
assert(Q:row=q)by(apply(Ya6 s hp h row q Ready(proj1(proj1 Group q InQ)));congruence).
subst q;destruct(Sep row InQ b len Piece)as(Cover & _).
destruct Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
assert(Find:exists q,List.In q(old0++fresh0) /\Yj s(if block then bs else tx)(record_offset spec)=Word(Yv q)).
{ destruct block;cbn in Member |- *;[destruct(Ybg s bs _ _ spec Bl Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybg s tx _ _ spec Tr Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q & I0 & Field0);assert(I:List.In q((old0++fresh0)++warm))by(apply in_or_app;now left).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(Q:row=q)by(apply(Ya6 s hp heap row q Ready Rq);congruence).
subst q;specialize(Aq packet bytes b len P Piece).
destruct Ready as(Base & Width0 & Wide & Live);destruct(Ycu s hp _ _ _ _ Live Base Wide b len Piece)as(L & Size & End).
right;refine(conj L(conj Size(conj _ _)));[unfold YS in *;lia|].
intros top At;unfold Yo in At,H,Hp;rewrite Hp in At,H;injection At as <-;injection H as <-.
split;[exact End|]. destruct Directory as(_ & _ & _ & _ & Index & _).
exists parts,(YacP s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.

Theorem YiMq {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->List.In spec tx_rows ->
Yo s hp ->Ybb s hp row ->Yj s tx(record_offset spec)=Word(Yv row) ->
forall b len,YV row b len ->YXz s dir buf packet b len.
Proof. exact(YfYO s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec false). Qed.

Theorem YiMb {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
96<=bytes ->Yo s hp ->Ybb s hp row ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv row)) ->
forall b len,YV row b len ->YXz s dir buf packet b len.
Proof.
intros(_ & h & parts & records & zones & old & fresh & ix & H & Directory & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX)Wide Hp R Field b len Piece.
pose proof(YaO s h ix Ready)as Ri.
assert(E:row=ix)by(apply(Ya6 s hp h row ix R Ri);rewrite Field in Name;now injection Name).
subst ix;destruct(SI b len Piece)as(Cover & _);pose proof(IX b len Piece)as Away.
destruct R as(Base & W & Stride & Live);destruct(Ycu s hp _ _ _ _ Live Base Stride b len Piece)as(L & Size & End).
right;refine(conj L(conj Size(conj _ _)));[unfold YS in *;lia|].
intros top At;unfold Yo in At,H,Hp;rewrite Hp in At,H;injection At as <-;injection H as <-.
split;[exact End|]. destruct Directory as(_ & _ & _ & _ & Index & _).
exists parts,(YacP s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.
End Q4N.

Module Qawp.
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
Import QaAP QAh QaT Qa9 QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import QaO Qbm Qbf QaR Qazl.
Import Qk2 Qe0 Qmy QcXL Qaz.
Definition YaDb {F}(s:state 64 F)bs tx(X:word 64->N->Prop):=
X(YE bs)52 /\forall hp r,Yo s hp ->Ybb s hp r ->
Yj s tx 40=Word(Yv r) ->forall b len,YV r b len ->X b len.

Lemma Yki6 {F}(s t:state 64 F)bs tx X:
Yl t=Yl s ->YaDb s bs tx X ->YaDb t bs tx X.
Proof.
intros Frame[K Old];split;[exact K|];intros hp r H R S.
apply(Old hp r);[change(Yo(Yl t)hp)in H;rewrite Frame in H;exact H|
destruct R as(B & W & Wide & Content);refine(conj B(conj W(conj Wide _)));apply(Ylh t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl(f_equal(@memaddrs 64 F)(eq_sym Frame)) (f_equal(@be 64 F)(eq_sym Frame)));intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))|
change(Yj(Yl t)tx 40=Word(Yv r))in S;rewrite Frame in S;exact S].
Qed.
Theorem Yd76 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->
YaDb u bs tx X ->YaDb z bs tx X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained(K & Cover).
split;[exact K|]. intros top q Pt Q SlotT b0 len Piece.
pose proof Tables as(_ & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec T Member)as(xs & row & ys & Eq & Bind & W & Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G row InR))as R.
pose proof(proj2 Bind)as Slot;change(Yj u tx 40=Word(Yv row))in Slot.
pose proof(YhvG start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained spec Member hp row H R Slot top q Pt Q SlotT)as E.
subst q;exact(Cover hp row H R Slot b0 len Piece).
Qed.
Import Q6F QaPV Q4N Qf8 QbC Qa6.



Lemma Yewe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->YaDb s bs tx X ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X s dir out) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
let Y:=Ygy s t X in YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs Y t dir out) /\YaDb t bs tx Y.
Proof.
intros owns M Sk Order Early[K Old]Init Run Y.
destruct(Yh5j s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out M Sk Order Early K Old Init Run)as(Final & Covers).
exact(conj Final(conj(or_introl K)Covers)).
Qed.
End Qawp.

Module QbCX.
Import Base Classical.
Import words.
Import panSem.
Import QaA Qbb Qbn QaT Qa9 QaG QmF.
Lemma YhN6 {F}(s:state 64 F)h hp bs tx msg old fresh warm os fs ws owns:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->List.Forall2(YaP s msg)message_access_rows ws ->
YcS s h owns((os++fs)++ws) ->
old=os /\fresh=fs /\warm=ws.
Proof.
intros B T W Final B1 T1 W1 G;split;[|split].
- apply(Yg8 s hp h bs _ _ _ B B1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yg8 s hp h tx _ _ _ T T1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yg8 s hp h msg _ _ _ W W1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto.
Qed.
End QbCX.

Module QcFn.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")YL2)(functions guestAst)=true /\keeps_key(strlit "bs")YL2 allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")YL2)(functions guestAst)=true /\keeps_key(strlit "ts")YL2 allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QbCX.
Theorem YeYN {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp old fresh warm,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) /\
YZ t bs tx msg fence first owns /\(forall a,YA msg 176 a ->memory t a=memory s a) /\
forall hp warm,Yo s hp ->List.Forall2(YaP s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb s hp r) ->forall r b k a,List.In r warm ->YV r b k ->YA b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)Disjoint Run.
pose proof Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold Yo in Ph;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ph;injection Ph as <-.
destruct(YyX s bs tx msg fence first hp owns Rt H)as(os0 & fs0 & ws0 & Block & TxRows & Warm & Gr & Recover).
assert(O:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ Bl Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(T:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ Tr TxRows);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
set(rows0:=(old++fresh)++ws0).
set(pinned:=fun(b:word 64)(k:N)=>(b=bs /\k=80)\/(b=tx /\k=72)\/(b=msg /\k=176)\/exists r,List.In r rows0 /\YV r b k).
assert(Range:forall b k,YtV pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & S)]]]|(-> & ->)];try(unfold sourceBase in Low;lia).
destruct(proj1(proj1 Gr r I))as(L & W & Wide & Live);exact(Ycu s hp _ _ _ _ Live L Wide b k S). }
assert(Away:Yat(YtV pinned buf)index).
{ intros b k q m[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & S)]]]|Buf]Seg.
- pose proof(Apart(n2w 88)(w2n bs+80-88)q m(or_introl(conj eq_refl eq_refl))Seg)as A.
unfold YS in *;change(w2n(n2w 88:word 64))with 88 in A;unfold sourceBase in Low;lia.
- apply(Apart _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
- destruct(proj1(Disjoint hp index H Name Ready q m Seg));[right|left];assumption.
- apply in_app_or in I as[I|I].
+ apply(Apart _ _ _ _(or_intror(or_intror(ex_intro _ r(conj I S))))Seg).
+ destruct(proj2(Disjoint hp index H Name Ready q m Seg)ws0 r b k Warm I(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))S);[right|left];assumption.
- exact(Scratch b k q m Buf Seg). }
destruct(Yac8 initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
destruct allocation_record_names as[(G1 & B1)(G2 & B2)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Keep:forall a,YhQ bs tx msg rows0 a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(r & b & k & I & S & Cell)]]].
- apply(Words bs 80 a(or_introl(conj eq_refl eq_refl))B);unfold YA in B;left;lia.
- apply(Words tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))T);unfold YA in T;right;lia.
- apply(Words msg 176 a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Msg);unfold YA in Msg;right;lia.
- apply(Words b k a(or_intror(or_intror(or_intror(ex_intro _ r(conj I S)))))Cell).
destruct(proj2(proj1 Gr r I)buf 64 b k Buf S);unfold YA in Cell;[right|left];lia. }
split.
{ intros h xs ys zs H0 BX TY WZ G0.
destruct(YhN6 s h hp bs tx msg old fresh ws0 xs ys zs owns Bl Tr Warm Gr BX TY WZ G0)as(<- & <- & <-);exact Keep. }
split;[exact(Recover t top Ptr A Span(Yao _ _ G1(allocation,s)C B1 _ _ Run) (Yao _ _ G2(allocation,s)C B2 _ _ Run)Dom Byte Keep)|].
split;[intros a W;apply Keep;right;right;left;exact W|].
intros h rs _ Rw Rready r b k a Member Seg Cell.
assert(E:rs=ws0)by(apply(Yg8 s h hp msg _ _ _ Rw Warm Rready);intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
subst rs;apply Keep;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact Member|auto].
Qed.
End QcFn.

Module Qb9y.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")YL2)(functions guestAst)=true /\keeps_key(strlit "bs")YL2 allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")YL2)(functions guestAst)=true /\keeps_key(strlit "ts")YL2 allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QcFn.
Theorem YdQX {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
YZ t bs tx msg fence first owns /\(forall a,YA msg 176 a ->memory t a=memory s a) /\
forall hp warm,Yo s hp ->List.Forall2(YaP s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb s hp r) ->forall r b k a,List.In r warm ->YV r b k ->YA b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run.
exact(proj2(YeYN initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)).
Qed.
End Qb9y.

Module Qa6P.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import QaLI Qc4 QiI QqU QhA Qaun Qb9y QVJ QjO QdJ QMW Qk2 QzI QgC Qe0 Qd2 QhX Qaqo.
Theorem YdQW {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
Tables s ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint Run.
destruct(YdQX initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final & MsgWords & WarmWords).
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=Yea s hp dir parts records zones).
set(pinned:=fun b k=>YLc bs tx(old++fresh)b k \/pieces b k \/(b=packet /\k=bytes)).
assert(PacketRange:88<=w2n packet /\24<=bytes /\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,YtV pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r & I & S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(Ycu s hp _ _ _ _ Live L Wide b k S).
- exact(YmL s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yat(YtV pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov & Rows & Lists).
exact(YA7 s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(Yac8 initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
set(more:=Yvu parts hp top).
assert(Shape:more=parts \/(more=YoK parts hp top /\w2n hp+24<=w2n top))
by(unfold more,Yvu;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> & _)];[exact P|left;exact P]).
assert(Ret:forall b k,Ycr parts records zones b k ->Ycr more records zones b k).
{ intros b k((p & n0 & P & L & U) & Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcF t top dir more records zones).
{ refine(YoN s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape
(Yao _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_ & _ & _ & (Cov & Rows & Lists) & _).
pose proof(YA7 s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YS in *;unfold YA in Cell;lia. }
assert(OwnBuf:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YA b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YA in Cell;[right|left];lia. }
assert(Fb:forall a,YA bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YA in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YA tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YA in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybb s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YzQ t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+ destruct(WarmReady r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+ intros b k Seg;apply Ret;exact(YaiY s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
split;[exact Final|exists top,more,records,zones,old,fresh,(Ydt index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- exact(Yki s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:Yay s hp r).
{ apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Ft;unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(YXd s t hp top dir parts records zones index(Ydt index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B & T & X & S & K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qa6P.

Module Qbeu.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Theorem YeYU {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(Yhh false,s)=(Some(panSem.Return rv),t) ->
YnK s t tx /\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128 /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros M Base Root Low Before Hi Align KB(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)Run.
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YLc bs tx(old++fresh)b k \/(b=n2w 88 /\k=prefix)).
assert(IdxEnd:w2n(Yv index)+88<=w2n hp)by(exact(proj2(Yc1 s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,YtV pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L & W & Wide & Live);exact(Ycu s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yat(YtV pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Yc1 s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(Yac8 initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & _ & _ & _ & _ & _ & _ & Words).
split.
- split.
+ unfold Yj;apply(Words tx 72);[left;right;left;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ intros aw Slot off In;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybg s tx _ _ spec Tr ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & W & Str).
change(Yj s tx 16=Word(Yv q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:YV q(Yv q)88)by(left;auto).
assert(Pin:pinned(Yv q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_ & _ & End).
assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
unfold Yj;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
* unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q)_ _ _ _ Own Seg);[right|left];lia.
- intros a Lo[End|(End & Outside)].
+ apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+ apply(Words(n2w 88)prefix);[right;auto|unfold YA,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qbeu.

Module QaSu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qim QnP QpL QnS QNM QUC Qi4 QanY Qad Qh6 Qe2 Qae Qaq QaL Qar Qxe QvM QyA QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaKe QaC3 QdJ QiI Qc4 QaG QQ QaAB Qes Qix.
Import QaAQ QMy Qcd.
Import Qd2 QAQ.
Import QaBl QdU.
Lemma YcCG {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out low length:
Yfd X origin s hp rows R out ->accounts_at s hp dir(Yuv rows R X)(YE3 rows)ks ns ord half ->
YcF s hp dir parts records zones ->Yvr dir records zones low ->
X(n2w 88)length ->low<=88+length ->
forall b len,YabI s hp dir rows R ks ns ord half parts records zones b len ->low<=w2n b.
Proof.
intros Group AT Dir Floor Old End b len Phys.
destruct(Yalx X origin s hp dir rows R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L & Size & _).
assert(Use:YS(n2w 88)length b len ->low<=w2n b)by(change(88+length<=w2n b \/ w2n b+len<=88 ->low<=w2n b);lia).
destruct Phys as[[Reg|Table]|Piece].
- apply Use;destruct(proj1(proj2(proj1 Group))_ _ Old)as(_ & _ & _ & Lists & Rows).
destruct Reg as[V|[[]|(ad & r & Member & [T|(-> & ->)])]];[exact(Lists b len V)|exact(proj1(Rows ad r Member)b len T)|exact(proj2(Rows ad r Member))].
- pose proof(YIf s hp dir _ _ _ b len _ _(Y0C _ _ _ _ _ ks ns ord half AT)
(YT9 s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Old)))as Disj.
apply Use;unfold YS in *;tauto.
- exact(Yun s hp dir parts records zones low(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
Qed.
End QaSu.

Module QaQ4.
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
Import QaHt Q78 Qpv QdV Qt4 Q18 QaEy Qf8 QIu.
Import Q3n Qbn Qb5 ProtectedGlobal Qc7.
Theorem YaBJ {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YnK s t tx /\forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Proof.
intros base owns Piece M K Low Hi Inv Run.
destruct(YKu s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
split;[exact(YaQY s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv(or_introl(conj eq_refl eq_refl))Low Hi Own G D Byte Words)|].
exact(conj(YcAr s t bs tx msg fence first owns buf 64(proj1 Inv)Own ltac:(lia)Hi Words)Words).
Qed.
End QaQ4.

Module QaVc.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import QaIn Qagv Qk2.
Import QaQ4 Q3n ProtectedGlobal QbXu.
Theorem Yanr {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->evaluate(p,s)=(None,t) ->YbA t msg.
Proof.
intros owns Piece M K Low Hi Inv Stable Run.
destruct(proj1 Inv)as(hp & os & fs & ws & H & _).
destruct(YKu s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(YgQX s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp 0 Inv Stable H(N.le_refl _)ltac:(lia)ltac:(lia)Low Hi _ D Byte _).
- refine(ProtectedGlobal.globals_check_sound(Yae false)_(Yvk _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
- intros a _ _;exact(Words a).
Qed.
End QaVc.

Module QWn.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QaQ4 Q3n QaVc Q18 ProtectedGlobal QaA Qbf QbW Qbb Qbn Qbm QaO.
Definition YAy {F}(s:state 64 F)bs(X:word 64->N->Prop):=
forall hp r,Yo s hp ->Yay s hp r ->
(Yj s bs 72=Word(Yv r) \/FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r))) ->
forall b len,YV r b len ->X b len.
Lemma Yazw {F}(s t:state 64 F)bs X:
Yl t=Yl s ->YAy s bs X ->YAy t bs X.
Proof.
intros E Old hp r H R S;apply(Old hp r);[change(Yo(Yl t)hp)in H;now rewrite E in H|change(Yay(Yl t)hp r)in R;now rewrite E in R|].
destruct S as[B|I];[left;change(Yj(Yl t)bs 72=Word(Yv r))in B;now rewrite E in B|right;change(FLOOKUP(globals(Yl t))(Yae false)=Some(ValWord(Yv r)))in I;now rewrite E in I].
Qed.
Theorem Yfl3 {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop)out:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->YAy s bs X ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X s dir out) ->
evaluate(p,s)=(None,t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X t dir out) /\YAy t bs X.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Run.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(YaBJ s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
split.
- refine(YgQA X origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ hp(conj Stop(conj Al(conj(N.le_refl _)Max))))_ Dom Byte(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)Final).
intros b len a Phys Cell0;apply Words;pose proof(Y2o X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len Phys)as Away;unfold YA,YS in *;lia.
- assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,Yay s hp r ->(forall b len,YV r b len ->YS buf 64 b len) ->YAQ t(Yv r)=YAQ s(Yv r)).
{ intros r Rdy A;assert(S:YV r(Yv r)88)by(left;auto).
pose proof(Yc1 s hp r _ _ Rdy S)as(_ & End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yv r)off=Yj s(Yv r)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YS in A;lia. }
unfold YAQ,YMC;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,Yay s hp q /\Yv q=Yv r /\(Yj s bs 72=Word(Yv q) \/FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv q))) /\(forall b len,YV q b len ->YS buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yv q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ(or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q & Q & Id & Old & Away).
assert(E:r=q)by(rewrite <-(Yqh t h r(YaO t h r Rt)),<-Id,(Same q Q Away);exact(Yqh s hp q(YaO s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End QWn.

Module QPS.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QaQ4 Q3n QaVc Q18 ProtectedGlobal QaA Qbf Qbb Qbn Qbm QaO.
Import QWn QbW Qcb.
Definition YPU {F}(s t:state 64 F) (p:word 64):=
forall a,YA p 88 a ->memory t a=memory s a.
Theorem Ydgf {F}(s t:state 64 F)hp bs block ix(X:word 64->N->Prop):
Yo s hp ->Yay s hp block ->Yay s hp ix ->
Yj s bs 72=Word(Yv block) ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yj t bs 72=Yj s bs 72 ->FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YPU s t(Yv block) ->YPU s t(Yv ix) ->
YAy s bs X ->YAy t bs X.
Proof.
intros Hp B I Field Name Cell NameEq HB HI Cover.
assert(Same:forall h r q,Yay t h r ->Yay s hp q ->Yv r=Yv q ->YPU s t(Yv q) ->r=q).
{ intros h r q R Q Eq Keep;assert(End:w2n(Yv q)+88<=w2n hp)by(exact(proj2(Yc1 s hp q _ _ Q(or_introl(conj eq_refl eq_refl))))).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yv q)off=Yj s(Yv q)off).
{ intros off O;unfold Yj;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YAQ t(Yv q)=YAQ s(Yv q))by(unfold YAQ,YMC;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite <-(Yqh t h r(YaO t h r R)),Eq,D;exact(Yqh s hp q(YaO s hp q Q)). }
intros h r P R[FieldT|NameT].
- assert(E:r=block)by(apply(Same h r block R B);[congruence|exact HB]).
subst r;exact(Cover hp block Hp B(or_introl Field)).
- assert(E:r=ix)by(apply(Same h r ix R I);[rewrite NameEq,Name in NameT;now injection NameT|exact HI]).
subst r;exact(Cover hp ix Hp I(or_intror Name)).
Qed.
End QPS.

Module QaLg.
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
Import QaAP QAh QaT Qa9 QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import QaO Qbm Qbf QaR Qazl.
Import QPS QWn Qeb.
Import ListNotations.
Theorem YceI {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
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
forall X,YAy u bs X ->YAy z bs X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit0 & Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(Yale u tx hp old fresh _ parts records zones T G Sep Key))as(stop & more & rs & zs & Grow & Step & End & Keep).
intros X Cover.
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg u bs _ _ YaC B Member)as(xs & q & ys & Eq & Bind & W & Str).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ysj));apply in_map_iff;exists(f,cmd);auto. }
assert(Closed:keeps_key(Yae false)Y9v cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Scan At))))as Code.
eapply(Ydgf u z hp bs q ix X);[exact H|exact(Strong q InQ(or_introl Old))|exact Ready|exact(proj2 Bind)|exact Name| |exact(Yao _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)| | |exact Cover].
- unfold Yj;apply(Keep bs 80);[exact(proj1 Regions)|unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- intros a InA;apply(Keep _ 88 a(Sep q InQ _ _(or_introl(conj eq_refl eq_refl)))InA).
- intros a InA;apply(Keep _ 88 a(SI _ _(or_introl(conj eq_refl eq_refl)))InA).
Qed.
End QaLg.

Module QTr.
Import QaA.
Import QmF.
Import Base Classical.
Import words.
Import panSem.
Import QakE Q8q QacD Qes Qix QyA Qc4 QaG Qbf QaO QaR QbI QaT Qa9 Qbm QbW Qad QaL Qaq Qe0 Qa4 Qar QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Open Scope N_scope.

Import Q4N QqU Qem QjO Qd2 Qcb Qbn QDZ QdL.
Import QOr QcV Qcq Qbb QdR.
Import Qak QPS QZ Qbx.
Lemma Y9Q {F}(s t:state 64 F)base specs xs ys:
List.Forall2(YaP s base)specs xs ->List.Forall2(YaP t base)specs ys ->
(forall spec,List.In spec specs ->Yj t base(record_offset spec)=Yj s base(record_offset spec)) ->
forall q,List.In q ys ->exists r,List.In r xs /\Yv q=Yv r.
Proof.
intros B;revert ys;induction B as[|spec r rest rs Bound Tail IH];intros ys T Words q J;inversion T;subst;[contradiction|].
lazymatch goal with Other:YaP t base spec ?peer|-_=>destruct J as[<-|J];[exists r;split;[now left|pose proof(proj2(proj1 Bound))as E;pose proof(proj2(proj1 Other))as E2;change(Yj t base(record_offset spec)=Word(Yv peer))in E2;rewrite Words in E2 by(now left);congruence]|]end.
destruct(IH _ ltac:(eassumption) (fun sp InS=>Words sp(or_intror InS))q J)as(item & I & E);exists item;auto using in_cons.
Qed.
Lemma YE0 {F}(s t:state 64 F)hp top r q:
Ybb s hp r ->Ybb t top q ->Yv q=Yv r ->
YPU s t(Yv r) ->q=r.
Proof.
intros R Q Eq Keep;pose proof R as(Base & Width & Stride & Live).
destruct(Ycu s hp _ _ _ _ Live Base Stride _ _(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yv r)off=Yj s(Yv r)off).
{ intros off O;unfold Yj;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YAQ t(Yv r)=YAQ s(Yv r))by(unfold YAQ,YMC;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite <-(Yqh t top q Q),Eq,D;exact(Yqh s hp r R).
Qed.
Theorem YdE6 {F}(s t:state 64 F)bs tx msg owns hp old fresh warm(X Y:word 64->N->Prop):
Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->Yje s bs tx msg owns X ->
(forall b len,X b len ->Y b len) ->
(forall spec,List.In spec(block_rows++[YaC]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
(forall r q top,List.In r((old++fresh)++warm) ->Yo t top ->Ybb t top q ->Yv q=Yv r ->
q=r \/(forall b len,YV q b len ->Y b len)) ->Yje t bs tx msg owns Y.
Proof.
intros Hp B T W G Cover Ext Bs Ts Msg Class top os fs ws H B1 T1 W1 G1 a At.
assert(Older:YhQ bs tx msg((old++fresh)++warm)a ->exists b len,Y b len /\YA b len a).
{ intros A;destruct(Cover hp old fresh warm Hp B T W G a A)as(b & len & Xb & C);exists b,len;auto. }
destruct At as[C|[C|[C|(q & b & len & I & Seg & Cell)]]];[apply Older;now left|apply Older;right;now left|apply Older;right;right;now left|].
assert(Origin:exists r,List.In r((old++fresh)++warm) /\Yv q=Yv r).
{ apply in_app_or in I as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(Y9Q s t bs _ _ _ B B1 Bs q J)as(r & K & E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Y9Q s t tx _ _ _ T T1 Ts q J)as(r & K & E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Y9Q s t msg _ _ _ W W1 Msg q J)as(r & K & E);exists r;split;[apply in_or_app;auto|exact E]. }
destruct Origin as(r & J & Eq);destruct(Class r q top J H(proj1(proj1 G1 q I))Eq)as[->|New].
- apply Older;right;right;right;exists r,b,len;auto.
- exists b,len;auto.
Qed.
End QTr.

Module QaBV.
Import Qcq.
Import panLang.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QaQ4 Q3n QaVc Q18 ProtectedGlobal QaA Qbf Qbb Qbn Qbm QaO.
Import QWn QbW Qcb.
Import QPS Qjb.
Import QTr QDZ Qawp QdL.
Import QlY QUI.
Lemma YQF {F}(s t:state 64 F)bs tx msg owns X:
Yl t=Yl s ->Yje s bs tx msg owns X ->Yje t bs tx msg owns X.
Proof.
intros E Cov hp old fresh warm H B T W G.
apply(Cov hp old fresh warm).
- change(Yo(Yl s)hp);rewrite <-E;exact H.
- change(List.Forall2(YaP(Yl s)bs)(block_rows++[YaC])old);rewrite <-E;exact B.
- change(List.Forall2(YaP(Yl s)tx)tx_rows fresh);rewrite <-E;exact T.
- change(List.Forall2(YaP(Yl s)msg)message_access_rows warm);rewrite <-E;exact W.
- eapply Yki;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)(eq_sym E))|exact(f_equal(@be 64 F)(eq_sym E))|].
intros;exact(f_equal(fun z=>memory z _)(eq_sym E)).
Qed.
Lemma YeHl {F}(s:state 64 F)bs tx msg owns(X Y:word 64->N->Prop):
(forall b len,X b len ->Y b len) ->Yje s bs tx msg owns X ->Yje s bs tx msg owns Y.
Proof. intros Ext C hp os fs ws H B T W G a A;destruct(C hp os fs ws H B T W G a A)as(b & len & Xb & V);exists b,len;auto. Qed.
Theorem Yd7B {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YZ s bs tx msg fence first owns ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yje s bs tx msg owns X ->(forall b len,X b len ->Y b len) ->(forall h r,Yo t h ->Yay t h r ->Yj t bs 72=Word(Yv r) ->forall b len,YV r b len ->Y b len) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->Yje t bs tx msg owns Y.
Proof.
intros owns M(hp & old & fresh & warm & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & B & T & W & Gr & ND & Bounds)
(_ & h0 & parts & records & zones & os & fs & ix & Ptr & Dir & Bt & Tt & Gt & Strong & Rest)Cov Ext Mark Run.
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs & r & ys & Eq & Slot & Wd & Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R & Apart).
destruct(Yoj s t bs(Yv r)rv(proj1 M)Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & Tab & Key & Val & Body).
assert(Ge:YcS en hp owns((old++fresh)++warm)).
{ eapply Yki;[exact Gr|reflexivity|exact(f_equal(@memaddrs 64 F)Entry)|exact(f_equal(@be 64 F)Entry)|];intros;exact(f_equal(fun z=>memory z _)Entry). }
pose proof(proj1(proj1 Ge r InR))as Re.
assert(He:Yo en hp)by(change(Yo(Yl en)hp);now rewrite Entry).
assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Entry).
assert(Keep:forall p size a,88<=w2n p ->24<=size ->w2n p+size<=w2n hp ->
(forall c k,YV r c k ->YS p size c k) ->YA p size a ->memory t a=memory s a).
{ intros p size a Low Wide End Sep Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YjU en fin hp r key(n2w 1)ret Re He Max Me Tab Key Val Body p size a Low Wide End);[|exact Cell].
apply(proj1(YeZ(fun c k=>c=p /\k=size)r));[intros c k x len[-> ->]In;exact(Sep x len In)|auto]. }
assert(Record:forall p size a,owns p size ->YA p size a ->memory t a=memory s a).
{ intros p size a O C;destruct(Bounds p size O)as(L & K & End);exact(Keep p size a L K End(fun c k S=>Apart p size c k O S)C). }
assert(BsWord:forall off,off+8<=80 ->Yj t bs off=Yj s bs off).
{ intros off Off;unfold Yj;apply(Record bs 80);[left;left;left;left;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(YdE6 s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply BsWord;apply in_app_or in J as[J|[<-|[]]];[exact(Yif _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;assert(Off:record_offset sp+8<=72)by(unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate || reflexivity).
unfold Yj;apply(Record tx 72);[left;left;right;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
unfold Yj;apply(Record fence(w2n first-w2n fence));[left;right;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(Yv p=Yv r))as[Same|Different].
+ right;destruct(Ybg t bs _ _ YaC Bt Member)as(us & row & vs & Er & SlotT & _).
assert(Old:List.In row os)by(rewrite Er;apply in_elt).
assert(Rt:Yay t h0 row)by(apply Strong;[apply in_or_app;auto|auto]).
pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yj s bs 72=Word(Yv r))in S0;change(Yj t bs 72=Word(Yv row))in S1.
assert(EqR:q=row)by(apply(Ya6 t top h0 q row Q(YaO t h0 row Rt));rewrite BsWord in S1 by lia;congruence).
subst q;exact(Mark h0 row Ptr Rt S1).
+ left;apply(YE0 s t hp top p q(proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:YV p(Yv p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base & Width & Stride & Live).
destruct(Ycu s hp _ _ _ _ Live Base Stride _ _ Header)as(L & Size & End).
apply(Keep(Yv p)88);try assumption.
intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence)_ _ c k Header S).
Qed.
End QaBV.

Module QaMU.
Import QmF.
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
Import QaAP QAh QaT Qa9 QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import QaO Qbm Qbf QaR Qazl.
Import Qasx QDZ QcXi QdL.
Import ListNotations.
Theorem Yd75 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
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
forall X,Yje u bs tx msg owns X ->Yje z bs tx msg owns X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit0 & Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(Yale u tx hp old fresh _ parts records zones T G Sep Key))as(stop & more & rs & zs & Grow & Step & End & Keep).
intros X Cover;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yb24 u z bs tx msg fence first hp stop owns X Runtime H(proj1 Grow)Dom Byte Cover).
intros os fs ws Block Tr Warm Gr.
assert(Part:forall r,List.In r(os++fs) ->Ybb u hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(Yg8 u hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(Yg8 u hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;intros a[C|[C|[C|(r & base & len & I & Seg & C)]]].
- exact(Keep bs 80 a(proj1 Regions)C).
- exact(Keep tx 72 a(proj1(proj2 Regions))C).
- exact(Keep msg 176 a(proj1(proj2 Heat))C).
- apply(Keep base len a);[|exact C]. apply in_app_or in I as[Early|Hot];[exact(Sep r Early base len Seg)|].
exact(YaiY u hp parts records zones msg(proj2 Heat)ws Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot base len Seg).
Qed.
End QaMU.

Module QsV.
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
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Definition Ydc {F}(s:state 64 F)(bs tx buf arr msg:word 64)owns X :=
YaDb s bs tx X /\ X buf 64 /\ X(n2w 88)(w2n arr+128-88) /\ YAy s bs X /\ Yje s bs tx msg owns X.
Lemma YyA {F}(s t:state 64 F)bs tx buf arr msg owns X:
Yl t=Yl s ->Ydc s bs tx buf arr msg owns X ->Ydc t bs tx buf arr msg owns X.
Proof. intros E(Mk & Buf & P & C & Look);exact(conj(Yki6 s t bs tx X E Mk)(conj Buf(conj P(conj(Yazw s t bs X E C)(YQF s t bs tx msg owns X E Look))))). Qed.
End QsV.

Module QaLL.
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
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Theorem Yc43 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(Ycyt en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaC spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(YYu en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime & Cat).
destruct(Ydkp en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaC spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_ & Words).
split;[exact(Yq8 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End QaLL.

Module QaTJ.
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
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Theorem YkD6 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->reached root start block_lookup_tail s ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
(forall u v r,reached root start after_block_read u ->Tables u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->Tables v) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Tables t.
Proof.
intros owns Tables M At Init Arg Slot Row Witness Run.
assert(Transfer:forall u v:state 64 F,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(YoL root start s t addr ret At(proj1 M)Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(Transfer s t Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Se:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(Ie:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yc43 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me(Transfer s en Entry Init)In Se Ie Exec)as(Tf & _).
exact(Transfer last t Exit(Witness before last ret Visit(Transfer fin before Next Tf)RunW)).
Qed.
End QaTJ.

Module Qcsq.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import QaIn Qagv Qk2.
Import QaiC QaIo QON Qmy.
Theorem YdQZ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->List.In spec(block_rows++[YaC]) ->Yj s bs(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
destruct(Ybg s bs _ _ spec Bl Member)as(xs & q & ys & Eq & (_ & Field) & Fmt & Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Qr:Ybb s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(YjU s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yb02 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L & Size & End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:old=os)by(apply(Yg8 s hp hp bs _ _ _ Bl Br);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]).
apply in_or_app;left;apply in_or_app;left;rewrite <-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(YeZ owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YA in *;lia.
- intros b k a Seg Cell;destruct Ready as(L & W & Wide & Live).
destruct(YgU s hp _ _ _ _ Live L Wide b k Seg)as(Lb & Min & End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(YeZ(YV index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(YcgF s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End Qcsq.

Module QbJz.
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
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import Qcsq Qfn Q9f.
Theorem YgQ6 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YbA t msg.
Proof.
intros owns M Inv Stable Addr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
apply(Ynm fin t msg Exit).
exact(YdQZ en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaC _ addr(n2w 1)rv Ie(Ynm s en msg Entry Stable)Member D Me T K V Body).
Qed.
End QbJz.

Module QbGo.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qfn QbXu.
Import QXn Qbf QbW QaO QU QY QZ QbI Qbm.
Theorem YhvL input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YnK en last tx /\forall b len a,owns b len ->YA b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
split.
- split.
+ unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros aw Slot off InOff;set(peer:=Build_record_table 16 20 24 32).
destruct(Ybg en tx _ _ peer Tr ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & W & Stride).
change(Yj en tx 16=Word(Yv q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V & Wd & Wide & Live) & Apart).
assert(Seg:YV q(Yv q)88)by(left;auto).
destruct(Ycu en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YS in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B[L0 E]Lo;destruct(Bounds b len B)as(_ & _ & End);apply Old;lia.
Qed.
End QbGo.

Module QbJA.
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
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QchZ QXn.
Theorem YgQ5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YnK s t tx /\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
destruct(YhL0 en fin bs pl rows n bo arr tx log buf msg fence first packet stop YaC _ addr(n2w 1)rv Member D T K V Me(proj1 Ie)Body)as((Aw & Fields) & Kept).
split.
- split.
+ change(Yj(Yl t)tx 16=Yj(Yl s)tx 16);rewrite Exit,<-Entry;exact Aw.
+ intros aw AwSlot off I;change(Yj(Yl t)aw off=Yj(Yl s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(Yj(Yl en)tx 16=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End QbJA.

Module Qbnf.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import QajF QaBl Qix QyA QnS Qc4 QaSu QdU QaEb QaAQ QnP QpL.
Theorem YfmL input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)out prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->YdB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X en dir out) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X last dir out).
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Run Time.
pose proof(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YcGB input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
destruct(Yhk after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
pose proof(proj1 Final)as(other & os & fs & ws & Other & Align & Hi & _).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Yao _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
refine(YgQA X origin en last hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Me AT(ex_intro _ next(conj Hn(conj Align Grow)))_ Dom Byte Gl Final).
assert(Lower:Yvr dir records zones lo)by(destruct Floor as(Lo & Recs & Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
intros b len a Phys Cell0;pose proof(YcCG X origin en hp dir registry R ks ns ord half parts records zones out lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yalx X origin en hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(_ & _ & End).
apply(YjH en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max ltac:(unfold YA in Cell0;lia)Nib);unfold lo,YA in *;try assumption;lia.
Qed.
End Qbnf.

Module Qb2S.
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

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Local Abbreviation setter := (Yh guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key YaSq)(functions guestAst) &&
keeps_key key YaSq setter)[strlit "bs";strlit "ts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Q6F.
Theorem Yeeg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp top r q,Yo s hp /\Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yay s hp r /\Yay t top q /\Yv r=dst /\Yv q=dst /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\
forall b len x,owns b len ->YA b len x ->memory t x=memory s x.
Proof.
intros owns M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _)Bin Tin Width D S Row ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & source & after & Fresh & ((_ & Sptr) & Sw & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(YawH s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya6 s hp hp q target(YaO s hp q Rq)Rt);congruence);subst q;clear I.
assert(SourceMember:List.In source(pre++target::tail))by(exact(proj2(middle_members pre tail target source)(or_intror Peer))).
destruct(YezZ s hp owns(pre++tail)target source key(proj1(proj1 Gr source SourceMember))Peer ltac:(congruence)ltac:(congruence))as(Fit & Q).
destruct(YbKg s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
exists hp,top,target,(Ydt target arrays).
exact(conj Ptr(conj P(conj Al(conj Span(conj Rq(conj Ready(conj(eq_sym Di)(conj(eq_sym Di)Origin)))))))).
Qed.
End Qb2S.

Module Qb9z.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import Qb2S QON QapZ Qbb QAH Qmy.
Theorem Yc44 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop)out:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Ygy s t X in mapped s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs X s dir out) ->
(forall h r,Yo s h ->Yay s h r ->Yv r=dst ->forall c k,YV r c k ->X c k) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YBs Y t dir out) /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\exists top q,Yo t top /\Yay t top q /\Yv q=dst /\forall b len,YV q b len ->Y b len.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Run.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Ycyt s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt & Cat).
destruct(Yeeg s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h & top & r & q & Ph & Hit & A & Grow & Ready & New & Id & IdT & Origin) & W).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & IxReady & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
destruct(Ybg s bs _ _ br B Bin)as(xs & item & ys & Eq & Bind & _).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya6 s hp hp r item(YaO s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yv item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(Yc42 X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>YaJH s t hp top X H T)).
intros b len a Phys Cell0;destruct(Yalx X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L & Width0 & End).
apply(YjU s t hp r key value rv(YaO s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Width0 End);[|exact Cell0].
apply(proj1(YeZ(fun c k=>c=b /\k=len)r));[|auto].
intros c k p size(-> & ->)Piece;exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones out p size Group AT Dir(Cov hp r H Ready Id p size Piece)(Sep r InR p size Piece)b len Phys).
- split;[exact W|]. exists top,q;refine(conj Hit(conj New(conj IdT _))).
exact(YaYH s t hp top X r q H Hit New(eq_trans IdT(eq_sym Id))Origin(Cov hp r H Ready Id)).
Qed.
End Qb9z.

Module Qch1.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import Qb2S QapZ Qbb QAH Qmy.
Import Qb9z QlY.
Import QbW QjS QON QaLI.
Theorem YceC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
forall h r,Yo t h ->Yay t h r ->FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv r)) ->
exists hp,Yo s hp /\Yay s hp r /\FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)).
Proof.
intros owns M Plain Addr Run top row Pt Rt EndName.
pose proof(proj1 Plain)as(h0 & os & fs & ws & Hh & Al & Max & BL & TL & MF & Fst & Limit0 & Bs & _).
destruct Plain as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(E:hp=h0)by(unfold Yo in H,Hh;rewrite H in Hh;now injection Hh);subst h0.
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
pose proof(Strong q InQ(or_introl Old))as Rq.
destruct(Yoj s t bs(Yv q)rv(proj1 M)Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & Tab & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);now rewrite Entry).
assert(Re:Yay en hp q)by(change(Yay(Yl en)hp q);rewrite Entry;exact Rq).
assert(Index:Yay en hp ix)by(change(Yay(Yl en)hp ix);rewrite Entry;exact Ready).
assert(Names:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false)).
{ change(FLOOKUP(globals(Yl t))(Yae false)=FLOOKUP(globals(Yl s))(Yae false)).
rewrite Exit,<-Entry;apply(YA5 en fin ret Me Body);cbn;tauto. }
rewrite Names,Name in EndName;injection EndName as Id.
assert(Away:Yat(YV ix)q).
{ apply YCx;intros b len c k S I;exact(IXapart b len c k(or_intror(or_intror(ex_intro _ q(conj InQ S))))I). }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yv ix)off=Yj s(Yv ix)off).
{ intros off O;change(Yj(Yl t)(Yv ix)off=Yj(Yl s)(Yv ix)off);rewrite Exit,<-Entry.
set(tab:=Yv ix);assert(Seg:YV ix tab 88)by(left;auto).
destruct(YaO en hp ix Index)as(L & W0 & Wide & Live);destruct(Ycu en hp _ _ _ _ Live L Wide tab 88 Seg)as(Low & Size & End).
unfold Yj;apply(YjU en fin hp q key(n2w 1)ret(YaO en hp q Re)Pe Max Me Tab K V Body tab 88 _ Low Size End(proj1(YeZ _ _)Away _ _ Seg)).
assert(off+8<=88)by(cbn in O;lia);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YAQ t(Yv ix)=YAQ s(Yv ix))by(unfold YAQ,YMC;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:row=ix)by(rewrite <-(Yqh t top row(YaO t top row Rt)),<-Id,D;exact(Yqh s hp ix(YaO s hp ix Ready))).
subst row;exists hp;auto.
Qed.
End Qch1.

Module QbSJ.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import QajF QaBl Qix QyA QnS Qc4 QaSu QdU QaEb QaAQ QnP QpL.
Import QbW Qbf Qcb Qbx QbM.
Lemma YdPl {F}(s t:state 64 F)(lo:N)(hp tab:word 64):
lo<=w2n tab ->w2n tab+88<=w2n hp ->
(forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->
YAQ t tab=YAQ s tab.
Proof.
intros Low End Keep;assert(Fields:forall i,i+8<=88 ->Yj t tab i=Yj s tab i).
{ intros i Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold YAQ,YMC;repeat rewrite Fields by lia;reflexivity.
Qed.
Theorem YceK input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall h r,Yo last h ->Yay last h r ->FLOOKUP(globals last)(Yae false)=Some(ValWord(Yv r)) ->
exists hp,Yo en hp /\Yay en hp r /\FLOOKUP(globals en)(Yae false)=Some(ValWord(Yv r)).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest).
pose proof Runtime as(heap & os & fs & ws & Hh & A & Max & _).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
rewrite(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run)in NameT.
change(FLOOKUP(globals en)(Yae false)=Some(ValWord(Yv r)))in NameT.
rewrite Name in NameT;injection NameT as Eq.
assert(End:w2n(Yv ix)+88<=w2n hp)by(exact(proj2(Yc1 en hp ix _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in *;try assumption;lia. }
assert(Er:r=ix)by(rewrite <-(Yqh last h r(YaO last h r R)),<-Eq, (YdPl en last lo hp(Yv ix)ltac:(lia)End Old);exact(Yqh en hp ix(YaO en hp ix Ready))).
subst r;exists hp;auto.
Qed.
End QbSJ.

Module Qch2.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 QjS.
Import QhA QAn.
Import Qalu Qes QaA QaG Qas QbC QqY Qrc QqU.
Import QajF QaBl Qix QyA QnS Qc4 QaSu QdU QaEb QaAQ QnP QpL.
Import QbW Qbf Qcb Qbx QbM.
Import QbSJ Qbm QaO QaR Qbb.
Theorem YceJ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall h r,Yo last h ->Yay last h r ->Yj last bs 72=Word(Yv r) ->
exists hp,Yo en hp /\Yay en hp r /\Yj en bs 72=Word(Yv r).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest).
pose proof Runtime as(heap & os & fs & ws & Hh & A & Max & _).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in *;try assumption;lia. }
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg en bs _ _ YaC B Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q old)by(rewrite Eq;apply in_elt);assert(InAll:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InAll(or_introl InQ))as Rq;pose proof(proj2 Slot)as Field;change(Yj en bs 72=Word(Yv q))in Field.
destruct Runtime as(heap0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(E:heap0=hp)by(unfold Yo in Ptr0,Ptr;rewrite Ptr in Ptr0;now injection Ptr0);subst heap0.
assert(Kept:Yj last bs 72=Yj en bs 72)by(unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(EqR:Yv q=Yv r)by congruence.
assert(Seg:YV q(Yv q)88)by(left;auto).
assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx(n2w 88)(w2n bs+80-88)).
{ left;unfold Ybp;right;right;right;right;right;auto. }
pose proof(proj2(proj1 G q InAll)_ _ _ _ Own Seg)as Away;change(88+(w2n bs+80-88)<=w2n(Yv q) \/w2n(Yv q)+88<=88)in Away.
assert(End:w2n(Yv q)+88<=w2n hp)by(exact(proj2(Yc1 en hp q _ _ Rq Seg))).
assert(Er:r=q)by(rewrite <-(Yqh last h r(YaO last h r R)),<-EqR, (YdPl en last lo hp(Yv q)ltac:(pose proof(proj1 Rq);unfold sourceBase in *;lia)End Old);exact(Yqh en hp q(YaO en hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qch2.

Module Qayp.
Import QaA.
Import QmF.
Import Base Classical.
Import words.
Import panSem.
Import QakE Q8q QacD Qes Qix QyA Qc4 QaG Qbf QaO QaR QbI QaT Qa9 Qbm QbW Qad QaL Qaq Qe0 Qa4 Qar QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Open Scope N_scope.

Import Q4N QqU Qem QjO Qd2 Qcb Qbn QDZ QdL.
Import QOr QcV Qcq Qbb QdR.
Import Qasx.
Theorem YjyA {F}(s t:state 64 F)bs tx msg fence first owns buf(X:word 64->N->Prop):
YZ s bs tx msg fence first owns ->owns buf 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
Yje s bs tx msg owns X ->Yje t bs tx msg owns X.
Proof.
intros R Buf Low High Dom Byte Keep Cov.
pose proof R as(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Rest).
apply(Yb24 s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r & b & len & I & S & Cell)]]];apply Keep;unfold YA in *;try lia.
pose proof(proj2(proj1 Gr r I)buf 64 b len Buf S);unfold YS in *;lia.
Qed.
Theorem Yjyz {F}(s t:state 64 F)bs tx msg fence first owns lo(X:word 64->N->Prop):
YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yje s bs tx msg owns X ->Yje t bs tx msg owns X.
Proof.
intros R Prefix Low Dom Byte Keep Cov.
pose proof R as(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Rest).
apply(Yb24 s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r & b & len & I & S & Cell)]]];apply(Keep hp H);unfold YA in *;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Live);destruct(Ycu s hp _ _ _ _ Live Base Stride b len S)as(L & Size & End);try lia.
pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len Prefix S)as Away;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qayp.

Module QbaT.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 QjS.
Import QhA QAn.
Import Qalu Qes QaA QaG Qas QbC QqY Qrc QqU.
Import QajF QaBl Qix QyA QnS Qc4 QaSu QdU QaEb QaAQ QnP QpL.
Import QbW Qbf Qcb Qbx QbM.
Import QbSJ Qbm QaO QaR Qbb.
Import Qayp QDZ QaQ4 Q3n Qc7.
Theorem Yd79 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall X,Yje en bs tx msg owns X ->Yje last bs tx msg owns X.
Proof.
intros owns D start At Nib lo L F I U P Init Run Time X Cover.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest).
pose proof Runtime as(heap & os & fs & ws & Hh & A & Max & _).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yjyz en last bs tx msg fence first owns lo X Runtime _ L Dom Byte _ Cover).
- left;left;left;unfold Ybp;right;right;right;right;right;auto.
- intros h H a Lo End;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;exact(Old a Lo End).
Qed.
Theorem YbBE {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->Yje s bs tx msg owns X ->Yje t bs tx msg owns X.
Proof.
intros owns Piece M K Low Hi T Run Cov.
destruct(YaBJ s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi T Run)as(_ & _ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YjyA s t bs tx msg fence first owns buf X(proj1 T)_ Low Hi Dom Byte Words Cov).
left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
Qed.
End QbaT.

Module QYY.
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
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qfn Q9f QbJz QaLL Qa2Z QUI Qip.
Import QbGo QbJA QXn.
Import Qbnf QyA Qix Qar Qaq Qad.
Import Qch1 QbSJ Qch2 QbM.
Definition YKt {F}(s t:state 64 F):=
forall h r,Yo t h ->Yay t h r ->FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv r)) ->
exists hp,Yo s hp /\Yay s hp r /\FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)).
Lemma YBD {F}(s u t:state 64 F):
YKt s u ->YKt u t ->YKt s t.
Proof. intros A B h r H R N;destruct(B h r H R N)as(p & P & Q & T);exact(A p r P Q T). Qed.
Lemma YFa {F}(s t:state 64 F):Yl t=Yl s ->YKt s t.
Proof.
intros E hp r P R Name;exists hp;split;[change(Yo(Yl t)hp)in P;now rewrite E in P|split;[change(Yay(Yl t)hp r)in R;now rewrite E in R|change(FLOOKUP(globals(Yl t))(Yae false)=Some(ValWord(Yv r)))in Name;now rewrite E in Name]].
Qed.
Definition YcI8 {F}(s:state 64 F)bs(X:word 64->N->Prop):=
forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len.
Lemma YaTx {F}(s t:state 64 F)bs X:Yl t=Yl s ->YcI8 s bs X ->YcI8 t bs X.
Proof. intros E Old h r H R S;apply(Old h r);[change(Yo(Yl t)h)in H;now rewrite E in H|change(Yay(Yl t)h r)in R;now rewrite E in R|change(Yj(Yl t)bs 72=Word(Yv r))in S;now rewrite E in S]. Qed.
Import QaBV QbaT QDZ.
End QYY.

Module Qbf6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacD Q4N Q8q QakE Qeb Qar QzT QpL QnS QaPa QaZ0 QaC3 QmA Qaq Qa4 Qcb QaG Qi4 QbM Qbf Qad Qae.

Open Scope N_scope.
Definition YdAy {F}(s:state 64 F)dir buf packet :=
exists hp ix,Yo s hp /\FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yay s hp ix /\
forall b len,YV ix b len ->
w2n dir<=w2n b /\w2n b+len<=w2n buf /\YXz s dir buf packet b len.

Theorem Yldy {F}(s:state 64 F)prior dir buf packet:
YatM prior buf dir buf s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
w2n buf<=w2n packet ->YdAy s dir buf packet.
Proof.
intros(hp & acc & ks & ns & ord & half & ix & H & A & FH & Hi & PB & GA & Base & AT & AS & GI & Width & Ready & Span & Sep)Name Low.
rewrite Name in GA;injection GA as <-.
assert(Protected:YYY s hp dir(YV ix)(YE3 YXt)).
{ apply(Y0C _ _ _ _ _ ks ns ord half).
apply(Y66 s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply Y6C;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists hp,ix;refine(conj H(conj GI(conj Width(conj Ready _)))).
pose proof(YaO s hp ix Ready)as(BaseIx & _ & Str & Live).
intros b len Seg;destruct(Span b len Seg)as(L & End).
destruct(Ycu s hp _ _ _ _ Live BaseIx Str b len Seg)as(B & Wide & Fit).
split;[exact L|split;[exact End|right]].
split;[exact B|split;[exact Wide|split;[left;lia|]]].
intros top Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split;[exact Fit|exists(YV ix),(YE3 YXt);split;[exact Protected|]].
exists b,len;exact(conj Seg(conj(N.le_refl _)(N.le_refl _))).
Qed.
End Qbf6.

Module QK0.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qbf6 Qar QbM Qcb QbW Qae.

Open Scope N_scope.
Definition YLt {F}(s:state 64 F) (dir buf:word 64):=
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b len,YV ix b len ->w2n dir<=w2n b /\ w2n b+len<=w2n buf.

Lemma Yb37 {F}(s:state 64 F)dir buf hp ix:
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->(forall b len,YV ix b len ->w2n dir<=w2n b /\ w2n b+len<=w2n buf) ->
YLt s dir buf.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Ya6 s hp h ix q(YaO s hp ix Ready)(YaO s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.

Lemma YiMo {F}(s:state 64 F)dir buf packet:
YdAy s dir buf packet ->YLt s dir buf.
Proof.
intros(h & ix & H & Name & Width & Ready & Places);apply(Yb37 s dir buf h ix Name Ready).
intros b n Seg;destruct(Places b n Seg)as(L & End & _);auto.
Qed.
End QK0.

Module Qbpj.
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

Import Qbf Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QVL QbA QqU Qes Qc9 Qe0 Qd2 Qa9 Qpv Qayn QUj QTK.
Import QF9 QhX Q4L.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:=
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Y2S s hp dir parts records zones(w2n fence) /\
forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Theorem YdQV {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
w2n msg+176<=w2n(Y8(memory s)msg 152) ->
w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX)A K.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tx & Fence & After & Top & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(more:=Y8C parts fence(w2n hp-w2n fence)).
destruct(YeTQ s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D & Slab).
assert(Ret:forall p len,Ycr parts records zones p len ->Ycr more records zones p len).
{ intros p len R;exact(YaKj _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[apply(Ybwp _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(Yhnu s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qbpj.

Module Qbpk.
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

Import Qbf Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QVL QbA QqU Qes Qe0 Qd2 Qa9 Qpv Qayn QUj QTK.
Import Qbpj QfL Qc9 QfJ Qx1 Qang Qaw2 Qc4 Qv9.
Lemma YfS0 {F}(s:state 64 F)hp dir parts records zones:
YcF s hp dir parts records zones ->Yj s dir 24=Word(n2w 0) ->
YcF s hp dir parts(fun _=>False)(fun _ _ _ _=>False).
Proof.
intros(H & Name & Low & Bounds & Index & Lists)Count.
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- destruct Index as[Empty|((keys & nodes & ord & half & pos & next & Apart & Ready & Nx & Twice & _) & _)].
+ now left.
+ pose proof(proj1(proj1 Ready))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Pos) & _).
change(Yj s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as <-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- constructor;intros;contradiction.
Qed.

Theorem YhsS {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence packet bytes:
YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
w2n fence<=w2n packet ->Yj s dir 24=Word(n2w 0) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)Gap Count.
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall q len,Ycr parts records zones q len ->Ycr parts none empty q len).
{ intros q len(Cover & _);split;[exact Cover|split;intros;contradiction]. }
exists hp,parts,none,empty,old,fresh,index;do 18(split;[shelve|]).
{ intros p len S;left;pose proof(proj2 Reads index Name Ready p len S);lia. }
Unshelve. all:try assumption.
- exact(YfS0 s hp dir parts records zones Dir Count).
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[|exact(proj2 Reads)]|intros;contradiction].
intros p len[Q|[(R & _)|(ad & k & A & _)]];[exact(proj1 Reads p len(or_introl Q))|contradiction|contradiction].
Qed.

Theorem YiAn {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj s dir 24=Word(n2w 0) ->
w2n msg+176<=w2n(Y8(memory s)msg 152) ->
w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap Catalog Count.
exact(YdQV s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Tables Own Gap
(YhsS s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qbpk.

Module QCI.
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
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import Qazl Qar Qbx Qa4.
Definition Yq3 {F}(s:state 64 F)hp parts records zones ix :=
Yay s hp ix /\ forall b len,YV ix b len -> Ycr parts records zones b len.
Theorem YhmT {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv ix:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcF u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\forall a,Yct key 20 a ->exists base len,parts base len /\YA base len a) ->
Yq3 u hp parts records zones ix ->
exists top more rs zs,w2n hp<=w2n top<=w2n Yy /\YoA hp parts records zones more rs zs /\
YcF z top dir more rs zs /\ Yq3 z top more rs zs ix.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand(Ready & Protect).
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv
M Base Root Target Look Build At Run Dir Al Bound Operand)as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|split]]].
- destruct Ready as(Low & Width & Stride & Contents);split;[exact Low|split;[exact Width|split;[exact Stride|]]].
apply(Yfr u z hp top _ _ _(table_lanes ix)_ Contents(proj1 Grow)Width eq_refl
(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros p n a Seg Cell;exact(Keep p n a(Protect p n Seg)Cell).
- intros p n Seg;apply(YVE hp parts records zones more rs zs p n(Protect p n Seg)
(proj2(Yc1 u hp ix p n Ready Seg))Step).
Qed.
End QCI.

Module QdpU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacD Q4N Q8q QakE Qeb Qar QzT QpL QnS QaPa QaZ0 QaC3 QmA Qaq Qa4 Qcb QaG Qi4 QbM Qbf Qad Qae.

Open Scope N_scope.
Import Qbpk Qco Qc4 Qd2 QCI QMy QAQ Qe2 QY Qbf6 Q2K QU Qxe Qat.
Theorem YiAa {F}(s:state 64 F)prior dir buf hp parts records zones:
YatM prior buf dir buf s ->
YcF s hp dir parts records zones ->Yj s dir 24=Word(n2w 0) ->
exists ix more,
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) /\Yas ix=60 /\
(forall b len,parts b len ->more b len) /\
YcF s hp dir more(fun _=>False)(fun _ _ _ _=>False) /\
Yq3 s hp more(fun _=>False)(fun _ _ _ _=>False)ix.
Proof.
intros(top & acc & ks & ns & ord & half & ix & H & A & FH & Hi & PB & GA & Base & AT & AS & GI & Width & Ready & Span & Sep)Dir Count.
destruct(YfS0 s hp dir parts records zones Dir Count)as(Hp & Name & Low & Bounds & Index & Lists).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
rewrite Name in GA;injection GA as <-.
pose(more:=fun b len=>parts b len \/YV ix b len).
assert(Protected:YYY s hp dir(YV ix)(YE3 YXt)).
{ apply(Y0C _ _ _ _ _ ks ns ord half).
apply(Y66 s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply Y6C;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists ix,more;split;[exact GI|split;[exact Width|split;[intros;now left|split]]].
- split;[exact Hp|split;[exact Name|split;[exact Low|split]]].
+ intros b n[Part|Seg];[exact(Bounds b n Part)|].
destruct(YaO s hp ix Ready)as(B & _ & Str & Live).
exact(Ycu s hp _ _ _ _ Live B Str b n Seg).
+ split;[|constructor;intros;contradiction].
left;destruct Index as[(k & nd & o & h & Ly & Head & E & Min & Ak & An & Ao & End & Apart)|
((k & nd & o & h & pos & next & Apart & R & Nx & Twice & _) & _)].
* exists k,nd,o,h;split;[exact Ly|split;[exact Head|split;[exact E|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros p n[Part|Seg];[exact(Apart p n Part)|].
apply(Y6C(YV ix)dir k nd o(2*h));[|exact Seg].
intros b len B c m C;apply(YIf s hp dir _ _ parts c m b len Protected);[|exact B].
apply(YT9 s hp dir parts(YE3 YXt)k nd o h c m);[left;auto 12|exact C].
* pose proof(proj1(proj1 R))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Pos) & _).
change(Yj s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as <-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- split;[exact Ready|intros b n Seg;split;[exists b,n;split;[now right|split;lia]|split;intros;contradiction]].
Qed.
End QdpU.

Module Qzi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacD Q4N Q8q QakE Qeb Qar QzT QpL QnS QaPa QaZ0 QaC3 QmA Qaq Qa4 Qcb QaG Qi4 QbM Qbf Qad Qae.

Open Scope N_scope.
Import Qbpk Qco Qc4 Qd2 QCI QMy QAQ Qe2 QY Qbf6 Q2K QU Qxe Qat.
Import QdpU Qix Qes QqU QdU.
Import QyA QvM.
Definition Yld {F} X(s:state 64 F)dir packet hp parts records zones :=
YBs X s dir packet hp parts records zones /\ exists ix,
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 s hp parts records zones ix.
Theorem YkEr {F}(s:state 64 F)prior bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YBs X s dir packet) ->
YatM prior buf dir buf s ->Yj s dir 24=Word(n2w 0) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(Yld X s dir packet).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & origin & registry & regions & Inv & Ac & Private) & IX)Slab Count.
destruct(YiAa s prior dir buf hp parts records zones Slab D Count)
as(ix & more & Named & Size & Extend & Dir & Protected).
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall b len,Ycr parts records zones b len ->Ycr more none empty b len).
{ intros b len((p & m & P & L & U) & _);split;[exists p,m;auto|split;intros;contradiction]. }
split;[exact T|exists hp,more,none,empty,old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|split;[|exists ix;auto]].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+ exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;split;[intros ad Bad;contradiction|intros q m(ad & k & Bad & _);contradiction].
Qed.

Lemma Y7K {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YBs X s dir packet).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & Storage & _) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat Storage)|exact IX].
Qed.
End Qzi.

Module QaHu.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC QaA Qsw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import Qeb Qzi QCI.
Lemma YHG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl t=Yl s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X t dir packet).
Proof.
intros Frame[Tables(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & (origin & registry & regions & Before & Accounts & Private) & ix & Named & Width60 & Live & Guard) & IX)].
assert(Move:forall h reg rs,YcS s h reg rs ->YcS t h reg rs).
{ intros h reg rs G;eapply Yki;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:Yld X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(YrS X origin s t hp registry regions packet Frame Before)|split;[change(YiX(Yl t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(Yay(Yl t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ YzQ _ _ _ _ _ _) /\ _ => split;[|exact After]end.
all:try match goal with |- _ /\ YzQ _ _ _ _ _ _ =>
split;[exact Packet|eapply Ya2S;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yty s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End QaHu.

Module Qxh.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qar QbM Qcb QbW Qac.
Definition Yq0 {F}(s t:state 64 F):=
forall top item,Yo t top ->FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv item)) ->Yay t top item ->
exists hp,Yo s hp /\ FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv item)) /\Yay s hp item.
Lemma YatX {F}(s t:state 64 F)hp top r:
Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) ->Yay s hp r ->
FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv r)) ->Yay t top r ->
Yq0 s t.
Proof.
intros P A B C D h q _ N R;assert(q=r)by(apply(Ya6 t h top q r(YaO t h q R)(YaO t top r D));rewrite C in N;now injection N).
subst q;exists hp;auto.
Qed.
Lemma YB5 {F}(s t:state 64 F):Yl t=Yl s ->Yq0 s t.
Proof.
intros E hp r H N R;exists hp;split;[change(Yo(Yl t)hp)in H;now rewrite E in H|split;[change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv r)))in N;now rewrite E in N|change(Yay(Yl t)hp r)in R;now rewrite E in R]].
Qed.
Lemma YDH {F}(s t u:state 64 F):Yq0 s t ->Yq0 t u ->Yq0 s u.
Proof. intros A B h r H N R;destruct(B h r H N R)as(p & P & G & Ready);exact(A p r P G Ready). Qed.
End Qxh.

Module QcFo.
Import Base.
Import words.
Import panSem.
Import Qc4 QnS QzT Qx1 QDz Q25 QMy QAQ Qxe QmA Qad.
Open Scope N_scope.

Definition Ybme(P Q:word 64->N->Prop)b len:=P b len \/Q b len.

Theorem YegJ {F}(s:state 64 F)hp dir P Q records extra az bz:
YcF s hp dir P records az ->YcF s hp dir Q extra bz ->
YcF s hp dir(Ybme P Q)(fun p=>records p /\extra p)(YFI az bz).
Proof.
intros D E;pose proof(YbWr s hp dir P Q records extra az bz D E)as(H & Name & Low & PB & I & Lists).
destruct E as(_ & _ & _ & QB & J & _).
set(vals:=fun p=>records p /\extra p).
pose proof(I:YYY s hp dir P(YacP s P(fun _ p=>vals p)))as AI.
pose proof(J:YYY s hp dir Q(YacP s Q(fun _ p=>extra p)))as AJ.
destruct(YI1 _ _ _ _ _ AI)as(ks & ns & ord & half & AT).
split;[exact H|split;[exact Name|split;[exact Low|split]]].
- intros b len[B|B];auto.
- split.
+ apply(Y0C _ _ _ _ _ ks ns ord half).
eapply Y66;[exact AT|reflexivity|reflexivity|reflexivity|intros;reflexivity| |].
* apply Y6C;intros b len[B|B]c k S.
-- exact(YIf s hp dir _ _ _ c k b len AI(YT9 _ _ _ _ _ _ _ _ _ _ _ AT S)B).
-- exact(YIf s hp dir _ _ _ c k b len AJ(YT9 _ _ _ _ _ _ _ _ _ _ _ AT S)B).
* intros v V u Agree;exact(V s(fun _ _ _ _ _=>eq_refl)).
+ destruct Lists as[L R C A Pairs Limit];constructor;try assumption.
* intros ad Known;destruct(R ad Known)as(b & n & B & Lo & Hi);exists b,n;split;[now left|auto].
* intros ad k b n Known Z;destruct(C ad k b n Known Z)as(x & m & B & Lo & Hi);exists x,m;split;[now left|auto].
Qed.
End QcFo.

Module Qbf7.
Import Base Classical.
Import words.
Import panSem.
Import QDz Qes Qix QyA Qc4 QaG Qpv QdU Qd2 Qxe QqU Qem QjO QvM Qaq QMW Qad QY Qae.
Open Scope N_scope.

Import finite_map.
Import QcFo Qzi QCI QbM Qar.
Theorem YaY1 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X hp privateParts privateRecords privateZones ix:
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YBs X s dir packet) ->
YcF s hp dir privateParts privateRecords privateZones ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yas ix=60 ->Yq3 s hp privateParts privateRecords privateZones ix ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet).
Proof.
intros(T & h & parts & records & zones & old & fresh & index & H & Dir & B & Tx & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & origin & registry & R & Before & Accounts & Own) & IX)
Private Named Size(Live & Guard).
pose proof(proj1 Private)as P;unfold Yo in H,P;rewrite H in P;injection P as <-.
set(rs:=fun p=>records p /\privateRecords p);set(zs:=YFI zones privateZones).
assert(Protect:forall b k,Ycr parts records zones b k ->Ycr(Ybme parts privateParts)rs zs b k).
{ intros b k(C & A & Z);split;[destruct C as(q & m & Q & L & U);exists q,m;split;[now left|auto]|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v & size & Known & Lower & Upper)_];destruct(Z p j v size O Known);unfold YS;lia. }
assert(JoinDir:YcF s h dir(Ybme parts privateParts)rs zs)by exact(YegJ s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:Yvr dir rs zs floor).
{ destruct Floor as(Low & FloorRecord & Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q & len & Known & L & U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YzQ s h(Ybme parts privateParts)rs zs msg).
{ destruct Heat as(C & warm & W & Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(PeerLive & Tab);split;[exact PeerLive|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:YkA registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR & PZ);split;[intros p[O _];exact(PR p O)|].
intros b len(p & j & [O _] & (q & size & Z & Low & High) & _).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YS;lia. }
split;[exact T|exists h,(Ybme parts privateParts),rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|split;[exists origin,registry,R;auto|exists ix]].
split;[exact Named|split;[exact Size|split;[exact Live|]]].
intros b len Seg;destruct(Guard b len Seg)as((p & m & Q & L & U) & RecordApart & ListApart).
split;[exists p,m;split;[now right|auto]|split].
+ intros ad[_ Known];exact(RecordApart ad Known).
+ intros ad k q cap[_ Known] [_(v & size & Z & StartQ & EndQ)].
destruct(ListApart ad k v size Known Z);unfold YS;lia.
Qed.
End Qbf7.

Module Qbzi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaym QLU Qbm QbI QaT Qa9 Qar Qbx Qa4 QZ Qaq QwO QaO.
Open Scope N_scope.
Import Parameters.
Import Qas.
Import Qeb QeB QaG QbM Qbn QjS Qe0 Qk2 Qdk.
Import Qbwg.
Import Qad QaIn QaL.
Definition builder_indices_apart ac st:=Yat(YV ac)st.
Lemma Ybb0 ac st:builder_indices_apart ac st ->builder_indices_apart st ac.
Proof. intros A b n c k S T;specialize(A c k b n T S);unfold YS in *;tauto. Qed.
Lemma YbU8 {F}(s t:state 64 F)hp top a b a':
Yay s hp b ->Yay t top a' ->Yv a'=Yv a ->
(a'=a \/w2n hp<=w2n(array_keys(table_arrays_at a'))) ->
builder_indices_apart a b ->builder_indices_apart a' b.
Proof.
intros R A Addr Rel Before base len p k S P.
destruct(Ya8g t hp top a a' base len A Addr Rel S)as[Old|New];[exact(Before base len p k Old P)|].
destruct(Yc1 s hp b p k R P);right;lia.
Qed.
End Qbzi.

Module Qa9w.
Import Qxh.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import Qb2S QON QapZ Qbb QAH Qmy.
Import Qb9z QK0 Qzi Qbf7 Qbzi QbA Qazk QiI.
Definition YawV {F}(s:state 64 F)dst:=
forall hp ix r,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->Yay s hp r ->Yv r=dst ->builder_indices_apart r ix.
Theorem YkCM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Ygy s t X in mapped s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
(forall h r,Yo s h ->Yay s h r ->Yv r=dst ->forall c k,YV r c k ->X c k) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YLt s dir buf ->YawV s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\
Yq0 s t /\ YLt t dir buf /\YawV t dst /\ Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yc44 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Ycyt s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt & Cat).
destruct(Yeeg s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h & top & r & q & Ph & Hit & A & Grow & Ready & New & Id & IdT & Origin) & W).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & IxReady & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item0 & Named & Width60 & Ready60 & Guard) & IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
destruct(Ybg s bs _ _ br B Bin)as(xs & item & ys & Eq & Bind & _).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya6 s hp hp r item(YaO s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yv item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv item0))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:Yay t top item0).
{ destruct Ready60 as(Base & Wi & Wide & Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(L & Size0 & End).
apply(YjU s t hp r key value rv(YaO s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(YeZ(YV item0)r)(Ybb0 r item0 Separated)b len Seg). }
split;[|split;[exact(YatX s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(Yb37 t dir buf top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:YabI s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(Yalx X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L & Size0 & End).
apply(YjU s t hp r key value rv(YaO s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(YeZ(fun c k=>c=b /\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Ya6 t h top ix' item0(YaO t h ix' ReadyI)(YaO t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Ya6 t h top r' q(YaO t h r' ReadyR)(YaO t top q New));congruence).
subst ix' r';exact(YbU8 s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold Y8;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & TF & _);unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qa9w.

Module QaLM.
Import Qxh.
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
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import Qb2S QON QapZ Qbb QAH Qmy.
Import Qb9z QlY.
Import Qa9w QK0 Qzi QaHu QbA.
Lemma YaCz {F}(s t:state 64 F)dir buf:
Yl t=Yl s ->YLt s dir buf ->YLt t dir buf.
Proof. intros E Old h r P N R;apply(Old h r);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv r)))in N;now rewrite E in N|change(Yay(Yl t)h r)in R;now rewrite E in R]. Qed.
Lemma Yb36 {F}(s t:state 64 F)dst:
Yl t=Yl s ->YawV s dst ->YawV t dst.
Proof. intros E Old h ix r P N A B Id;apply(Old h ix r);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv ix)))in N;now rewrite E in N|change(Yay(Yl t)h ix)in A;now rewrite E in A|change(Yay(Yl t)h r)in B;now rewrite E in B|exact Id]. Qed.
Theorem Yhu8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
YLt s dir buf ->YawV s(Y8(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
Yq0 s t /\YLt t dir buf /\YawV t(Y8(memory t)bs 72) /\Y8(memory t)tx 40=Y8(memory s)tx 40 /\exists Y,(forall b len,X b len ->Y b len) /\YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\
forall h r,Yo t h ->Yay t h r ->Yj t bs 72=Word(Yv r) ->forall b len,YV r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h & os & fs & ws & _ & _ & _ & BL & TL & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)rv(proj1 M)Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(YHG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yo en h ->Yay en h r ->Yv r=Yv q ->forall b len,YV r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yo(Yl en)hp)in P;now rewrite Entry in P|change(Yay(Yl en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:Y8(memory s)bs 72=Yv q)by(change(theWord(Yj s bs(record_offset YaC))=Yv q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(YkCM en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaC spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(YaCz s en dir buf Entry Span)(Yb36 s en _ Entry Away)Body)
as(FinalIx & Origin & SpanF & ApartF & ReadF).
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(Yc44 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaC spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final & W & top & row & Hp & R & Id & All).

set(Y:=Ygy en fin X)in *.
assert(Cell:Yj fin bs 72=Yj en bs 72).
{ unfold Yj;apply(W bs 80);[left;left;left;left;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:Y8(memory t)bs 72=Yv q).
{ change(Y8(memory(Yl t))bs 72=Yv q);rewrite Exit;unfold Y8;change(theWord(Yj fin bs 72)=Yv q);rewrite Cell;change(theWord(Yj en bs(record_offset YaC))=Yv q);rewrite D;reflexivity. }
split;[exact(YDH s en t(YB5 s en Entry)(YDH en fin t Origin(YB5 fin t Exit)))|].
split;[exact(YaCz fin t dir buf Exit SpanF)|split;[rewrite BindT;exact(Yb36 fin t _ Exit ApartF)|split]].
- change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YHG fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:Yay fin hp r)by(change(Yay(Yl t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yj fin bs 72=Word(Yv r))by(change(Yj(Yl t)bs 72=Word(Yv r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Ya6 fin hp top r row(YaO fin hp r Rf)(YaO fin top row R));change(Yj en bs 72=Word(Yv q))in D;congruence).
subst r;exact All.
Qed.
End QaLM.

Module QcFp.
Import Qxh.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import QajF QaBl Qix QyA QnS Qc4 QaSu QdU QaEb QaAQ QnP QpL.
Import Qbnf QK0 Qbf7 Qzi QbA Qazk QbM QiI Qa4.
Theorem YhvJ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->YdB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X en dir packet) ->
YLt en dir buf ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdB last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X last dir packet) /\ Yq0 en last /\ YLt last dir buf /\Y8(memory last)tx 40=Y8(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(YfmL input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YcGB input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
destruct(Yhk after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
pose proof(proj1 Final)as(other & os & fs & ws & Other & Align & Hi & _).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Yao _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:Yvr dir records zones lo)by(destruct Floor as(Lo & Recs & Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YjH en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in *;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yae true)=Some(ValWord(Yv item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:Yay last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base & W & Wide & Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;pose proof(Slab b len Seg);pose proof(YgU _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD & _);apply Keep;unfold YA in C;lia. }
split;[|split;[exact(YatX en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(YaY1 last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YoN en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:YabI en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(YcCG X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yalx X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_ & _ & End).
apply Keep;unfold YA in C;lia.
- exact(Yb37 last dir buf next item NamedT Ret(Span hp item H Named Ready60)).
- unfold Y8;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h & os0 & fs0 & ws0 & Ptr & A & Lim & BT & TF & FM & MF & FP & _);
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcFp.

Module QbtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import Qe3 Qbn QeB Qe9 Qae Qad.
Theorem Yb1m input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first bs pl rows n bo arr lo buf hp,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\Yl first=Yl b /\
(first=sys \/Y0G Yk9 b YqL first sys) /\
sourceBase<=w2n bs /\FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\YEJ first bs pl rows n bo arr /\
w2n YF<=w2n bs /\w2n(YE bs)+64<=w2n arr+128 /\
initialized_builder_tables first lo buf Yvp /\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
88<=w2n lo /\sourceBase<=w2n lo /\Yo first hp /\w2n buf+64<=w2n hp<=w2n Yy.
Proof.
intros D start Sys Cut U P.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)as M.
destruct(YajB input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & At & First & Same & Which & J & W & Key & Hb & Block & Builders).
pose proof(Yn _ _ _ _ _ _ At First)as Root.
pose proof(Ybwg b first hdr bs pl rows n bo arr Same W Block Key Hb
(YmH input ctxt s0 k first _ first D Root(reached_root _ _))J Builders)as Prepared.
destruct(YcUf input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & top & ws & wslo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(YfZ start b b0(proj1 M)At Site)as <-.
destruct Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _);destruct W as(_ & B & _ & _ & Rlo & Rend & _).
rewrite B in Base;injection Base as <-;pose proof(proj1 O)as Before.
pose proof(proj1(proj2 Block))as BsKey;destruct Builders as(lo & buf & hp & Earlier & Ptr & Al & Size & Buf & Built).
destruct J as(h & key & log & rec & tab & _ & _ & _ & _ & _ & _ & _ & Sep & _).
exists b,first,bs,pl,rows,n,bo,arr,lo,buf,hp;refine(conj At(conj First(conj Same(conj Which(conj _(conj _(conj Prepared(conj _(conj _(conj Built(conj Buf(conj _(conj _(conj Ptr Size))))))))))))));try lia.
change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B.
Qed.
End QbtY.

Module QbJB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import Qe3 Qbn QeB Qe9 Qae Qad.
Import QbJ QFX QFH QFw Qcg QbtY.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QGj QcG Qdy.
Definition Yd04 {F}(start first:state 64 F)lower lo buf:=
Ye8K sys_body first first lo buf(strlit "process_message_call") \/
(exists previous,lower=previous+1 /\YdG9 start first lower lo buf).
Theorem YiNq input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body sys ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first lo buf,reached QG.entry_call start YaW b /\reached YaW b sys_body first /\
Yl first=Yl b /\(first=sys \/Y0G Yk9 b YqL first sys) /\
initialized_builder_tables first lo buf Yvp /\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
sourceBase<=w2n lo /\(exists hp,Yo first hp /\w2n buf+64<=w2n hp<=w2n Yy) /\
forall fin rv,lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
Yd04 start first lower lo buf ->
exists before last,reached sys_body first YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last /\YEV first lo buf before.
Proof.
intros D start Sys Cut U P.
destruct(Yb1m input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & bs & pl & rows & n & bo & arr & lo & buf & hp & At & First & Same & Which & Low & Bs & Prepared & Front & Key & Builder & Buf & Lo & BaseLo & H & Size).
pose proof(Yn _ _ _ _ _ _ At First)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Init:YEV first lo buf first).
{ split;[exact(path_mapped _ _ _ _ M Root)|split;[reflexivity|split;[intros a _ _;reflexivity|exists hp;split;[exact H|lia]]]]. }
exists b,first,lo,buf;refine(conj At(conj First(conj Same(conj Which(conj Builder(conj Buf(conj BaseLo(conj(ex_intro _ hp(conj H Size))_)))))))).
intros fin rv Time Run[Msg|(prev & -> & Sites)].
- exact(YluA input ctxt s0 k first fin lower bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Msg).
- exact(YluD input ctxt s0 k first fin prev bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Sites).
Qed.
End QbJB.

Module Qcsr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QeM Qdv Qbt Qat Qrv Qae QlA.
Import alignment.

Import QbJ QfC Qcm Qf1 QcI Qct Qdg Qlb QbO QdK QaS.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Ycgm(p:prog 64):=match p with
|Seq(panLang.Call(Some(None,None))f[])_=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Lemma Yf8Q:
forallb(YaE Ycgm YlE)(functions guestAst)=true /\
forallb(YaE Ycgm Yjl)(functions guestAst)=true /\
forallb(YaE Ycgm writer_family)(functions guestAst)=true /\
YjK[]sys_body=true /\YhO sys_body=true /\excludes_site YlV Yl9 sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yf8S:Ycgm YeX=true.
Proof. rewrite system_incorporate_shape;reflexivity. Qed.
Theorem Yi8h {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YeX s ->lower<=clock s ->Y7 s.
Proof.
intros M B U P At Time;destruct Yf8Q as(W & I & _).
refine(YkX Ycgm start s _ lower W I eq_refl eq_refl _ _ _ M B U P Yf8S At Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yi8i {F}(first before:state 64 F)low:
code first=Yi ->YaG low(globals first) ->reached sys_body first YeX before ->
YaG low(globals before).
Proof.
intros C Init At;destruct Yf8Q as(_ & _ & Table & Marks & Pure & No).
assert(NoInit:forall q y args,reached sys_body first q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:Yao0 sys_body first low 0).
{ apply(YaMc sys_body first low C Marks);intros lower Old key sh tail st Site Bound.
exact(YadY sys_body first lower(Ykk low)C(Y1P sys_body first low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YadY sys_body first 0(Ykk low)C(Y1P sys_body first low C NoInit 0 Saved)
Ycgm Table Init Pure _ _ At Yf8S(N.le_0_l _)).
Qed.
End Qcsr.

Module QCo.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import Qe3 Qbn QeB Qe9 Qae Qad.
Import QbJ QFX QFH QFw Qcg QbtY.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbJB Qcsr QacD QB8 Qc1 QaW QbJ Qaw QaS Qeb.
Import Q1P Qc9 QaI QZ.
Import QbW Qa5p Qbzi Qa4 Qcb Qar QbM Qaq.
Definition YAj {F}(s:state 64 F):=forall hp ac st,Yo s hp ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ac)) ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv st)) ->
Yay s hp ac ->Yay s hp st ->builder_indices_apart ac st.
Example system_account_index_name:
forallb(Qah.entry_ok(Yae false)Qew.YgW)(functions guestAst)=true /\
keeps_key(Yae false)Qew.YgW sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yd1b {F}(s t:state 64 F)lo buf(hp top:word 64)p:
code s=Yi ->reached sys_body s p t ->sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->
initialized_builder_tables s lo buf Yvp ->Y9c lo buf s t ->
memaddrs t=memaddrs s ->be t=be s ->w2n hp<=w2n top ->YAj t.
Proof.
intros C At Low Fit Built Keep Dom Byte Grow.
destruct(Ya5e s lo buf hp Low Fit Built)as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(Move:forall r,Yay s hp r ->(forall b n,YV r b n ->w2n lo<=w2n b /\ w2n b+n<=w2n buf) ->Yay t top r).
{ intros r(Base & W & Wide & Live)Span;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a S Cell;pose proof(Span b n S);unfold YA in Cell;apply Keep;lia. }
pose proof(Sa(Yv ac)88(or_introl(conj eq_refl eq_refl)))as LA.
pose proof(Ss(Yv st)88(or_introl(conj eq_refl eq_refl)))as LS.
assert(Ar:Yay t top ac)by(apply(Move ac Ra);intros b n S;pose proof(Sa b n S);lia).
assert(Sr:Yay t top st)by(apply(Move st Rs);intros b n S;pose proof(Ss b n S);lia).
intros h a b Ptr N0 N1 R0 R1.
rewrite(proj2(Yam _ _(proj1 system_account_index_name)_ _ _ _ C(proj2 system_account_index_name)At)),Na in N0.
rewrite(proj1(Ya0J s t p C At)),Ns in N1.
assert(a=ac)by(apply(Ya6 t h top a ac(YaO t h a R0)(YaO t top ac Ar));now injection N0).
assert(b=st)by(apply(Ya6 t h top b st(YaO t h b R1)(YaO t top st Sr));now injection N1).
subst a b;intros x k y l X Y;left;pose proof(Sa x k X);pose proof(Ss y l Y);lia.
Qed.
End QCo.

Module QMP.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QCo Qa9w Qxh QYY QWn Qbzi Qar QbM Qad QbA QY Qaq.
Open Scope N_scope.

Lemma Yack {F}(s t:state 64 F):
YKt s t ->Yq0 s t ->YAj s ->YAj t.
Proof.
intros Ac St Old h a b P N M A B;destruct(Ac h a P A N)as(h0 & H & R & G);destruct(St h b P M B)as(h1 & H1 & G1 & R1).
unfold Yo in H,H1;rewrite H in H1;injection H1 as <-;exact(Old h0 a b H G G1 R R1).
Qed.

Definition YrR {F}(s:state 64 F)bs :=
YAj s /\ YawV s(Y8(memory s)bs 72).

Lemma Yao3 {F}(s t:state 64 F)bs:
Yq0 s t ->
(forall h item,Yo t h ->Yay t h item ->
Yj t bs 72=Word(Yv item) \/ FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv item)) ->
forall W,YAy s bs W ->forall b len,YV item b len ->W b len) ->
(exists tab,Yj t bs 72=Word tab) ->
YrR s bs ->YrR t bs.
Proof.
intros Origin Advance(tab & Cell) (Names & Block).
assert(Transfer:forall h st r,Yo t h ->FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st)) ->
Yay t h st ->Yay t h r ->(Yj t bs 72=Word(Yv r) \/ FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv r))) ->builder_indices_apart r st).
{ intros h st r P Name Rs Rr Select;destruct(Origin h st P Name Rs)as(h0 & H & N & Ready).
intros b len c k S T.
refine(Advance h r P Rr Select(fun b len=>forall c k,YV st c k ->YS b len c k)_ b len S c k T).
Unshelve. intros p ac Hp A Choice.
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
intros b0 n0 S0 c0 k0 T0;destruct Choice as[C|G];[|exact(Names h0 ac st H G N A Ready b0 n0 c0 k0 S0 T0)].
assert(Eq:Yv ac=Y8(memory s)bs 72)by(change(Yv ac=theWord(Yj s bs 72));now rewrite C).
exact(Block h0 st ac H N Ready A Eq b0 n0 c0 k0 S0 T0). }
split.
- intros h ac st P Na Ns A B;exact(Transfer h st ac P Ns B A(or_intror Na)).
- intros h st r P N B A Eq;apply(Transfer h st r P N B A);left.
change(Yv r=theWord(Yj t bs 72))in Eq;rewrite Cell in Eq;cbn in Eq;now rewrite Eq.
Qed.
End QMP.

Module QaFC.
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
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qfn Q9f QbJz QaLL Qa2Z QUI Qip.
Import QbGo QbJA QXn.
Import Qbnf QyA Qix Qar Qaq Qad.
Import Qch1 QbSJ Qch2 QbM.
Import QaBV QbaT QDZ QYY QK0 Qzi QaHu QaLM QcFp QMP Qxh QbA Qa9w QCo.
Lemma Yach {F}(s:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->exists tab,Yj s bs 72=Word tab.
Proof.
intros(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _).
destruct(Ybg s bs _ _ YaC Rows ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & _ & (S & _)).
exists(Yv q);exact(proj2 S).
Qed.
Lemma YKc {F}(s t:state 64 F)bs:
Yl t=Yl s ->YrR s bs ->YrR t bs.
Proof.
intros E(A & B);split;[exact(Yack s t(YFa s t E)(YB5 s t E)A)|].
change(YawV t(Y8(memory(Yl t))bs 72));rewrite E;exact(Yb36 s t _ E B).
Qed.
Theorem YeAT input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
YLt s dir buf ->YrR s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yq0 s t /\YLt t dir buf /\ YrR t bs /\ Y8(memory t)tx 40=Y8(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje s bs tx msg owns X ->Yje t bs tx msg owns Y) /\YKt s t /\YcI8 t bs Y /\YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YoL block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(YB5 s t Eq)|]. split;[exact(YaCz s t dir buf Eq Span)|split;[exact(YKc s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>Y8(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YQF s t bs tx msg owns X Eq)|];split;[exact(YFa s t Eq)|split;[exact(YaTx s t bs X Eq Cover)|]];exact(YHG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YHG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yo en h ->Yay en h r ->Yj en bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yo(Yl en)hp)in Hp;now rewrite Entry in Hp|change(Yay(Yl en)hp r)in R;now rewrite Entry in R|change(Yj(Yl en)bs 72=Word(Yv r))in S;now rewrite Entry in S]. }
destruct(Yhu8 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(YaCz s en dir buf Entry Span)(proj2(YKc s en bs Entry InitialSep))Exec)as(OriginM & SpanM & ApartM & WM & Y & Ext & Reg & Block).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root To),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YceC en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(YceK input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(YceJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(YhvJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YHG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(YaCz fin before dir buf Next SpanM)RunW ltac:(lia))as(Done & OriginW & SpanW & WW).
assert(SepF:YrR fin bs)by(exact(conj(Yack en fin Am OriginM(proj1(YKc s en bs Entry InitialSep)))ApartM)).
assert(SepW:YrR last bs).
{ apply(Yao3 before last bs OriginW);[|exact(Yach last bs tx msg fence first owns(proj1 Done))|exact(YKc fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0 & Ptr & R & B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0 & Ptr & R & N1);exact(Older h0 r Ptr R(or_intror N1)). }
split;[exact(YDH s en _(YB5 s en Entry) (YDH en fin _ OriginM(YDH fin before _(YB5 fin before Next) (YDH before last _ OriginW(YB5 last t Exit)))))|].
split;[exact(YaCz last t dir buf Exit SpanW)|split;[exact(YKc last t bs Exit SepW)|split]].
{ change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-Entry;change(Y8(memory last)tx 40=Y8(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yd7B en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YQF s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YQF last t bs tx msg owns Y Exit).
exact(Yd79 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YQF fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(YBD s en t(YFa s en Entry)(YBD en fin t _(YBD fin before t(YFa fin before Next)(YBD before last t _(YFa last t Exit))))).
- exact(YceC en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yd7 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(YceK input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(YaTx last t bs Y Exit);intros hp r H R S.
destruct(YceJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd7 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0 & P0 & R0 & S0).
exact(YaTx fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YHG last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
End QaFC.

Module Qa00.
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
Import Qes Qix QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yae true)Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yd74 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->YdB u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X u dir packet) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->
YdB z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X z dir packet).
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
pose proof(Yg1P start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained)as Next.
destruct Input as(Runtime & Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
assert(Body:List.In cmd YYT)by(change(List.In cmd(map snd Ysj));apply in_map_iff;exists(f,cmd);auto).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yae flag)Y9v cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(proj1 Next)|].
eapply Yddf;[exact Cat|exact Dom|exact Byte|exact(Yao _ _ vector_index_closed(cmd,u)Code(Ks false)_ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep((Packet & Warm) & Storage & ix & Named & Width & Ready & Safe).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & Msg & Top & _).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Yale u tx h old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YhcT start en u z cmd h dir parts records zones rv X packet Body M Base Root(Yn _ _ _ _ _ _ Build Here)Storage Dir
ltac:(intros key K;destruct(Operand key K);auto)Run)as(top & more & rs & zs & Grow & Step & End & Done).
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
- split;[exact(proj1(YbNT u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End))|].
exact(Ya2S u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Warm Keep).
- split;[exact Done|exists ix];split;[rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|split;[exact Width|split]].
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr u z h top _ _ _(table_lanes ix)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros p len a S C;exact(Keep p len a(Safe p len S)C).
+ intros p len S;exact(YVE h _ _ _ _ _ _ _ _(Safe p len S)(proj2(Yc1 u h ix p len Ready S))Step).
Qed.
End Qa00.

Module QaXQ.
Import Qxh.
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
Import Qes Qix QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Import Qa00 QK0 QbA.
Theorem YfmJ {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->YdB u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X u dir packet) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->
YLt u dir buf ->Yq0 u z /\ YLt z dir buf /\Y8(memory z)tx 40=Y8(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime & Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
assert(Body:List.In cmd YYT)by(change(List.In cmd(map snd Ysj));apply in_map_iff;exists(f,cmd);auto).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yae flag)Y9v cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & Storage & ix & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & Max & BT & TF & FM & MF & FP & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Yale u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YhmT start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))
as(top & more & rs & zs & Grow & Step & End & Live & GuardT).
split;[exact(YatX u z hp top ix H Named Ready60 ltac:(rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(Yb37 z dir buf top ix);[rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
unfold Y8;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
Qed.
End QaXQ.

Module QAk.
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
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA QaXQ Qa00.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv st)) ->
Yay s hp st ->forall b len,YV st b len ->X b len.
Lemma YaPB {F}(s t:state 64 F)(X Y:word 64->N->Prop):
Yq0 s t ->(forall b n,X b n ->Y b n) ->named_storage_index_covered s X ->named_storage_index_covered t Y.
Proof.
intros O Ext Cover hp st H N R b len Seg;destruct(O hp st H N R)as(h & P & G & Live);apply Ext;exact(Cover h st P G Live b len Seg).
Qed.
Import Qbf6 Q4N.
Lemma YiMn {F}(s:state 64 F)dir buf packet:
YdAy s dir buf packet ->named_storage_index_covered s(YXz s dir buf packet).
Proof.
intros(h & ix & H & Named & Width & Ready & Guard)hp st P N R b len Seg.
assert(st=ix)by(apply(Ya6 s hp h st ix(YaO s hp st R)(YaO s h ix Ready));rewrite Named in N;now injection N).
subst st;exact(proj2(proj2(Guard b len Seg))).
Qed.
Definition YOd {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
YdB u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X u dir packet) /\
YLt u dir buf /\YrR u bs /\w2n buf<=w2n(Y8(memory u)tx 40) /\named_storage_index_covered u X.
Lemma Yav5 {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl v=Yl u -> YOd u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YOd v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg & Span & S & Ptr & Cov);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(YaCz u v dir buf E Span)|split;[exact(YKc u v bs E S)|]]].
split;[change(w2n buf<=w2n(Y8(memory(Yl v))tx 40));now rewrite E|exact(YaPB u v X X(YB5 u v E)(fun _ _ H=>H)Cov)].
Qed.
End QAk.

Module Qb2T.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU Qab Qaa Qaf QN.
Import finite_map.
Import QaG Qbf Qac Qaq QdL QDZ QaR Qi4 Qar Qbm Qcb QbW Qbn QaO Qbb Qad QY QaI QbM QaA5 QJ QQ QG Qvd Qae Qa4 QaL.
Open Scope N_scope.

Lemma Yg3c(base other:word 64)len size(X:word 64->N->Prop):
8<=len ->w2n base+len<=dimword 64 ->0<size ->
(forall a,YA base len a ->exists b n,X b n /\YA b n a) ->
(forall b n,X b n ->YS b n other size) ->YS base len other size.
Proof.
intros Min End Pos Cover Away.
set(x:=N.max(w2n base)(N.min(w2n other)(w2n base+len-8))).
assert(B:w2n(n2w x:word 64)=x)by(rewrite w2n_n2w,N.mod_small;unfold x;lia).
destruct(Cover(n2w x)ltac:(unfold YA;rewrite B;unfold x;lia))as(p & cap & Own & Word).
specialize(Away p cap Own);unfold YA in Word;rewrite B in Word;unfold x in Word;unfold YS in *;lia.
Qed.
Lemma YhLR {F}(s t:state 64 F)bs tx msg fence first region X hp top r st:
YZ s bs tx msg fence first region ->Yje s bs tx msg region X ->
Yo s hp ->Ybb s hp r ->Yj s bs 72=Word(Yv r) ->
Yay t top st ->Yat X st ->Yat(YV r)st.
Proof.
intros(h & os & fs & ws & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _)Cover H R Field Ready Apart.
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ybg s bs _ _ YaC Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & E & (_ & Slot) & _).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=r)by(apply(Ya6 s hp hp q r(proj1(proj1 Gr q J))R);change(Yj s bs 72=Word(Yv q))in Slot;rewrite Field in Slot;now injection Slot);subst q.
destruct R as(L & W & Wide & Live);destruct Ready as(Lt & Wt & Sz & Ct).
intros b n c k Seg Other;destruct(Ycu s hp _ _ _ _ Live L Wide b n Seg)as(_ & Mn & Fit).
pose proof(YgU t top _ _ _ _ Ct Lt Sz c k Other)as(_ & Mk & _).
apply(Yg3c b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Apart p len c k O Other)].
intros a Cell;eapply(Cover hp os fs ws H Bl Tr Wa Gr);right;right;right;exists r,b,n;auto.
Qed.

Definition YaRq {F}(s:state 64 F)row:=
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->Yat(YV row)ix.
Lemma YdTP {F}(s t:state 64 F)row:
Yl t=Yl s ->YaRq s row ->YaRq t row.
Proof.
intros E Old h ix P N R;apply(Old h ix);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv ix)))in N;now rewrite E in N|change(Yay(Yl t)h ix)in R;now rewrite E in R].
Qed.
Theorem YdhP {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X r:
mapped initial ->base_addr initial=n2w Parameters.sourceBase ->reached QG.entry_call initial(Yhh true)s ->
Yo s hp ->alignment.aligned 3 hp ->w2n hp<=w2n Yy ->Parameters.sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->alignment.aligned 3 buf ->Ya s(mlstring.strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YS b n buf 64) ->YCY s hp buf X ->
YZ s bs tx msg fence first region ->Yje s bs tx msg region X ->
Ybb s hp r ->Yj s bs 72=Word(Yv r) ->
evaluate(Yhh true,s)=(Some(panSem.Return ret),t) ->YaRq t r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover R Field Run.
destruct(YdZs initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top & P & A & Grow & next & Name & Width & Ready & Apart) & _).
intros h ix _ N Ri;assert(ix=next)by(apply(Ya6 t h top ix next(YaO t h ix Ri)(YaO t top next Ready));rewrite Name in N;now injection N).
subst ix;refine(YhLR s t bs tx msg fence first region X hp top r next Tables Cover H R Field Ready _).
intros b n c k Z Seg;exact(Apart b n c k(or_introl Z)Seg).
Qed.
End Qb2T.

Module QdpV.
Import QOr QdL.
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
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.
Import Q6F Qa4.
Theorem YlnR {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydc s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[YaC]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall p,((exists os fs ws,List.Forall2(YaP s bs)(block_rows++[YaC])os /\List.Forall2(YaP s tx)tx_rows fs /\List.Forall2(YaP s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv p))) ->Yj s bs 72<>Word(Yv p) ->YPU s t(Yv p)) ->
(forall hp top r q,Yo s hp ->Yo t top ->Yay s hp r ->Yay t top q ->
Yj s bs 72=Word(Yv r) ->Yv q=Yv r ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
Ydc t bs tx buf arr msg owns(Ygy s t X).
Proof.
intros(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Span & Name & Width & Start & Ready & Rest)
(_ & top & ps & rs & zs & oldt & fresht & it & Pt & Dt & Bt & Tt & Gt & StrongT & RestT) ((Key & TxCoverage) & Buf & Prefix & Index & Cover)Bs Tx Msg NameEq Peer Reloc.
set(Y:=Ygy s t X);assert(Ext:forall b len,X b len ->Y b len)by(intros;now left).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs & mark & ys & E & Slot & _).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
pose proof(Strong mark(in_or_app _ _ _(or_introl Old))(or_introl Old))as R.
pose proof(proj2 Slot)as Field;change(Yj s bs 72=Word(Yv mark))in Field.
destruct(Ybg t bs _ _ YaC Bt Member)as(xs1 & qt & ys1 & E1 & SlotT & _).
assert(OldT:List.In qt oldt)by(rewrite E1;apply in_elt).
pose proof(StrongT qt(in_or_app _ _ _(or_introl OldT))(or_introl OldT))as Rt.
pose proof(proj2 SlotT)as FieldT;change(Yj t bs 72=Word(Yv qt))in FieldT.
pose proof(Bs YaC Member)as Bs72;change(Yj t bs 72=Yj s bs 72)in Bs72.
assert(Eq:Yv qt=Yv mark)by congruence.
assert(CoverMark:forall h q,Ybb t h q ->Yv q=Yv mark ->forall b len,YV q b len ->Y b len).
{ intros h q Q Loc;assert(q=qt)by(apply(Ya6 t h top q qt Q(YaO t top qt Rt));congruence).
subst q;exact(YaYH s t hp top X mark qt H Pt Rt Eq(Reloc hp top mark qt H Pt R Rt Field Eq)(Index hp mark H R(or_introl Field))). }
destruct(YyX s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
assert(Class:forall p q h,(List.In p((os++fs)++ws) \/FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv p))) ->Ybb s hp p ->Ybb t h q ->Yv q=Yv p ->
q=p \/forall b len,YV q b len ->Y b len).
{ intros p q h Track P Q Loc;destruct(classical_dec(Yv p=Yv mark))as[Same|Diff].
- right;apply(CoverMark h q Q);congruence.
- left;apply(YE0 s t hp h p q P Q Loc);apply Peer;[destruct Track as[J|N];[left;exists os,fs,ws;auto|now right]|congruence]. }
assert(Ct:Yje t bs tx msg owns Y)by(exact(YdE6 s t bs tx msg owns hp os fs ws X Y H Bl Tr Wa Gr Cover Ext Bs Tx Msg
(fun p q h J _ Q Eq=>Class p q h(or_introl J)(proj1(proj1 Gr p J))Q Eq))).
refine(conj(conj(Ext _ _ Key)_)(conj(Ext _ _ Buf)(conj(Ext _ _ Prefix)(conj _ Ct)))).
- intros h q Ph Q FieldHere;set(sp:=Build_record_table 40 52 56 8);assert(InS:List.In sp tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ sp Tr InS)as(us & p & vs & Ex & Fs & _).
assert(J:List.In p((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Ex;apply in_elt).
pose proof(proj1(proj1 Gr p J))as P;pose proof(proj2 Fs)as F0;change(Yj s tx 40=Word(Yv p))in F0.
pose proof(Tx sp InS)as Same;change(Yj t tx 40=Yj s tx 40)in Same.
destruct(Class p q h(or_introl J)P Q ltac:(congruence))as[->|New];[intros b len I;apply Ext;exact(TxCoverage hp p H P F0 b len I)|exact New].
- intros h q Ph Q[Post|Post].
+ apply(CoverMark h q(YaO t h q Q));congruence.
+ assert(EqI:Yv q=Yv ix)by(rewrite NameEq,Name in Post;now injection Post).
destruct(Class ix q h(or_intror Name)(YaO s hp ix Ready)(YaO t h q Q)EqI)as[->|New];[intros b len I;apply Ext;exact(Index hp ix H Ready(or_intror Name)b len I)|exact New].
Qed.
End QdpV.

Module QbtZ.
Import QOr QdL.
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
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.
Import Q6F Qa4.
Import QdpV Q9o.
Theorem YlnS {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydc s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[YaC]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall p,((exists os fs ws,List.Forall2(YaP s bs)(block_rows++[YaC])os /\List.Forall2(YaP s tx)tx_rows fs /\List.Forall2(YaP s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv p))) ->Yj s bs 72<>Word(Yv p) ->YPU s t(Yv p)) ->
Yo s cap ->YnP s cap bo output bs row ->
(exists top q,Yo t top /\Yv q=Yv row /\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\YnP t top bo output bs q) ->
Ydc t bs tx buf arr msg owns(Ygy s t X).
Proof.
intros S T W Bs Tx Msg Name Peer H Row(top & new & Pt & Addr & Loc & Ret).
apply(YlnR s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X S T W Bs Tx Msg Name Peer).
intros hp h r q Hr Hq Ri Qi Field E.
assert(hp=cap)by(unfold Yo in H,Hr;rewrite H in Hr;now injection Hr);subst hp.
destruct Row as(_ & (_ & Field0) & _ & _ & _ & Ready & _).
assert(r=row)by(apply(Ya6 s cap cap r row(YaO s cap r Ri)Ready);congruence);subst r.
destruct Ret as(_ & _ & _ & _ & _ & ReadyT & _).
assert(q=new)by(apply(Ya6 t h top q new(YaO t h q Qi)ReadyT);congruence);now subst q.
Qed.
End QbtZ.

Module Qblr.
Import QOr QdL.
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
Import QhX QMW Qazl QavM QhO QbM QayO QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.
Import Qa4.
Import Qew Qi4 Qcq QbtZ Q9o Q6F Qah QxM QaPT.
Definition YbQ0 {F}(s:state 64 F)bs tx msg b len:Prop:=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/
exists p,b=Yv p /\len=88 /\Yj s bs 72<>Word b /\
((exists os fs ws,List.Forall2(YaP s bs)(block_rows++[YaC])os /\
List.Forall2(YaP s tx)tx_rows fs /\List.Forall2(YaP s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yae false)=Some(ValWord b)).
Local Example storage_index_keeps_account_index:
forallb(Qah.entry_ok(Yae false)YgW)(functions guestAst)=true /\
keeps_key(Yae false)YgW(Yh guestFn_idx_start_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhc3 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output rv:
mapped s ->evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydc s bs tx buf arr msg owns X ->
Yb0(YbQ0 s bs tx msg)s t ->
Yo s cap ->YnP s cap bo output bs row ->
(exists top q,Yo t top /\Yv q=Yv row /\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\YnP t top bo output bs q) ->
Ydc t bs tx buf arr msg owns(Ygy s t X).
Proof.
intros M Run S T W Keep H Row Ret.
pose proof(proj1 S)as(h & os & fs & ws & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
assert(Word:forall p len off,YbQ0 s bs tx msg p len ->off+8<=len ->w2n p+len<=dimword 64 ->Yj t p off=Yj s p off).
{ intros p len off Reg Bound Fit;unfold Yj;apply(Keep p len _ Reg);unfold YA;rewrite Yq by lia;lia. }
eapply(YlnS s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output S T W);try eassumption.
- intros spec J;apply(Word bs 80);[left;auto| |pose proof(w2n_lt tx);lia].
apply in_app_or in J as[J|[<-|[]]];[exact(Yif _ _ block_rows_checked _ J)|reflexivity].
- intros spec J;apply(Word tx 72);[right;left;auto| |pose proof(w2n_lt fence);lia].
unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate || reflexivity.
- intros spec J;apply(Word msg 176);[right;right;left;auto| |pose proof(w2n_lt first);lia].
destruct J as[<-|[<-|[]]];vm_compute;discriminate || reflexivity.
- destruct storage_index_keeps_account_index as(Closed & AtKey);exact(Yao _ _ Closed(_,s)(proj1 M)AtKey _ _ Run).
- intros p Track Apart a C;apply(Keep(Yv p)88 a);[right;right;right;exists p;auto|exact C].
Qed.
End Qblr.

Module Qcss.
Import QOr QdL.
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
Import QhX QMW Qazl QavM QhO QbM QayO QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.
Import Qa4.
Import Qew Qi4 Qcq QbtZ Q9o Q6F Qah QxM QaPT.
Import Qblr QYY QbA.
Lemma Yhco {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
Yb0(YbQ0 s bs tx msg)s t ->YKt s t.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Span & Name & Width & Start & Ready & _)Names Keep h q P R N.
rewrite Names,Name in N;injection N as Eq.
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Bl Member)as(xs & mark & ys & E & Slot & W & Str).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
assert(Im:List.In mark(old++fresh))by(apply in_or_app;now left).
assert(Away:Yj s bs 72<>Word(Yv ix)).
{ intro Bad;pose proof(proj2 Slot)as Field;change(Yj s bs 72=Word(Yv mark))in Field.
assert(mark=ix)by(apply(Ya6 s hp hp mark ix(proj1(proj1 G mark Im))(YaO s hp ix Ready));congruence).
subst mark;change(Yas ix=20)in W;lia. }
assert(Q:q=ix).
{ apply(YE0 s t hp h ix q(YaO s hp ix Ready)(YaO t h q R));[congruence|].
intros a C;apply(Keep(Yv ix)88 a);[right;right;right;exists ix;auto 8|exact C]. }
subst q;exists hp;auto.
Qed.
End Qcss.

Module Qcst.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb2T Qcss QMP QCo Qbzi Qa9w QYY QbA QaG QbW Qcb Qar QY Qad QbM Qae Qa4 Qaq.
Open Scope N_scope.

Theorem Yhmb {F}(s t:state 64 F)bs hp top ix next old q:
Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
Yj s bs 72=Word(Yv old) ->Yay s hp old ->
FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv next)) ->Yay t top next ->
Yv next=Yv ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
Yj t bs 72=Word(Yv q) ->Ybb t top q ->
(q=old \/YaRq t q) ->YKt s t ->YrR s bs ->
YrR t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class A(Pair & Block).
assert(Identify:forall h st,FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st)) ->Yay t h st ->st=next).
{ intros h st N R;apply(Ya6 t h top st next(YaO t h st R)(YaO t top next Rnext));rewrite Nt in N;now injection N. }
split.
- intros h a st H Na Ns Ra Rs;rewrite(Identify h st Ns Rs).
destruct(A h a H Ra Na)as(h0 & P0 & Ra0 & Na0);unfold Yo in P0,P;rewrite P in P0;injection P0 as <-.
apply Ybb0;apply(YbU8 s t hp top ix a next Ra0 Rnext Loc Move).
exact(Ybb0 a ix(Pair hp a ix P Na0 Nx Ra0 Rx)).
- intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(Yv r=theWord(Yj t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(Ya6 t h top r q(YaO t h r Rr)Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite <-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply Ybb0;apply(YbU8 s t hp top ix old next Rold Rnext Loc Move).
apply Ybb0;apply(Block hp ix old P Nx Rx Rold);change(Yv old=theWord(Yj s bs 72));now rewrite Read.
Qed.
End Qcst.

Module QwY.
Import QOr QdL.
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
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.
Import QAk Qxh QMP QaFC Qcst Qzi QaHu QbA Qi4.
Definition Y2n {F}(s:state 64 F)(bs:word 64):=
forall h ix,Yo s h ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yay s h ix ->w2n bs<=w2n(Yv ix).
Definition Ykf {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
YdB s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) /\
named_storage_index_covered s X /\YrR s bs /\Y2n s bs.
Lemma YhbU {F}(s t:state 64 F)bs:
Yq0 s t ->Y2n s bs ->Y2n t bs.
Proof. intros Orig Bound h ix P N R;destruct(Orig h ix P N R)as(h0 & H & G & Ready);exact(Bound h0 ix H G Ready). Qed.
Lemma Y3y {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl t=Yl s ->Ykf s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Ykf t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg & Cov & Sep & Floor);pose proof(YB5 s t E)as O.
exact(conj(YHG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)(conj(YaPB s t X X O(fun _ _ A=>A)Cov)(conj(YKc s t bs E Sep)(YhbU s t bs O Floor)))).
Qed.
Theorem Yf9R {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Ykf s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YdB t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X t dir packet) ->
Ydc s bs tx buf arr msg owns X ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->Yb0 X s t ->
Ykf t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Initial & Cov & Sep0 & Floor0)Done(_ & Buf & Prefix & Index & Cover)Nt Nf Keep.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
assert(Origin:Yq0 s t).
{ intros top q P N R;rewrite Nt,Nx in N;injection N as Eq.
assert(q=st)by(apply(YE0 s t hp top st q(YaO s hp st Rst)(YaO t top q R));[congruence|intros a C;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C)]).
subst q;exists hp;auto. }
refine(conj Done(conj(YaPB s t X X Origin(fun _ _ A=>A)Cov)(conj _(YhbU s t bs Origin Floor0)))).
apply(Yao3 s t bs Origin);[|exact(Yach t bs tx msg fence first owns(proj1 Done))|exact Sep0].
destruct(YyX s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs & row & ys & Er & Bound & _).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:Yay s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
intros top q P R Select W CW;refine(Ydgf s t hp bs row ix W H Rdy Ready(proj2 Bound)Name _ Nf _ _ CW top q P R Select).
- unfold Yj;destruct(Cover hp os fs ws H Bl Tr Warm Gr(bs+n2w 72)%w ltac:(left;unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia))as(b & len & O & C);exact(Keep b len _ O C).
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _(or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _(or_introl(conj eq_refl eq_refl)))C).
Qed.
End QwY.

Module QwS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae.
Import Qcb.
Import Qi4.
Import Qaq.
Import QaO.
Import Qac.
Import QbM.
Import QaG.
Import Qad.
Import QwY QOr QTr QbW Qk2 QdL QDZ QsV QPS Qzi Qix QhX QjS Qa9 QaT Qbb Qar QY QZ QaI.

 
Definition YjJ {F}(s:state 64 F)(bs tx buf arr:word 64):=
forall hp old fresh ix,Yo s hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->Ybb s hp r) ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
w2n arr+128<=w2n(Yv ix) /\Yat(YLc bs tx(old++fresh))ix /\
Yat(fun b len=>b=buf /\len=64)ix.

Lemma YKV {F}(s t:state 64 F)bs tx buf arr:
Yl t=Yl s ->YjJ s bs tx buf arr ->YjJ t bs tx buf arr.
Proof.
intros E P hp old fresh ix H B T R G I.
change(Yo(Yl t)hp)in H;
change(List.Forall2(YaP(Yl t)bs)(block_rows++[YaC])old)in B;
change(List.Forall2(YaP(Yl t)tx)tx_rows fresh)in T;
change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv ix)))in G;
change(Yay(Yl t)hp ix)in I;rewrite E in H,B,T,G,I.
assert(Dom:memaddrs s=memaddrs t)by(exact(f_equal(fun z=>memaddrs z)(eq_sym E))||(change(memaddrs(Yl s)=memaddrs(Yl t));now rewrite E)).
assert(Be:be s=be t)by(change(be(Yl s)=be(Yl t));now rewrite E).
assert(Mem:memory s=memory t)by(change(memory(Yl s)=memory(Yl t));now rewrite E).
refine(P hp old fresh ix H B T _ G I).
intros r In;destruct(R r In)as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ylh t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Lemma Yr0 {F}(s:state 64 F)h1 h2 base specs xs ys:
List.Forall2(YaP s base)specs xs ->List.Forall2(YaP s base)specs ys ->
(forall r,List.In r xs ->Ybb s h1 r) ->(forall r,List.In r ys ->Ybb s h2 r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaP s base spec ?peer|-_=>
assert(E:r=peer)by(apply(Ya6 s h1 h2 r peer(Rx r(or_introl eq_refl))(Ry peer(or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);unfold Yj in A,B;congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma Y1W {F}(s t:state 64 F)base specs xs(len:N):
memaddrs t=memaddrs s ->w2n base+len<dimword 64 ->(forall spec,List.In spec specs ->record_offset spec+8<=len) ->
(forall a,YA base len a ->memory t a=memory s a) ->
List.Forall2(YaP s base)specs xs ->List.Forall2(YaP t base)specs xs.
Proof.
intros D Fit Off K X;induction X as[|spec r rest xs((M & G) & W)X IH];constructor.
- split;[split;[now rewrite D|]|exact W].
unfold Yj in *;rewrite K;[exact G|].
pose proof(Off spec(or_introl eq_refl));unfold YA;rewrite Yq by lia;lia.
- apply IH;intros q I;apply Off;now right.
Qed.

Lemma YcgC:forall spec,List.In spec(block_rows++[YaC]) ->record_offset spec+8<=80.
Proof. intros spec I;cbn[block_rows YaC List.app List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma Yazd:forall spec,List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.

 
Theorem Ya91 {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
memaddrs v=memaddrs u ->be v=be u ->Yb0 X u v ->
Ykf u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Ydc u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yae true)=FLOOKUP(globals u)(Yae true) ->
YjJ u bs tx buf arr ->YjJ v bs tx buf arr.
Proof.
intros D Be Keep(Initial & Cov & _ & _)(_ & _ & _ & _ & Cover)Nt P hp' old' fresh' ix H' B' T' R' G' I'.
destruct Initial as(Runtime & hu & parts & records & zones & o0 & f0 & ix0 & Hu & Dir & B0 & T0 & G0 & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
 
assert(Eix:ix=st).
{ apply(YE0 u v hu hp' st ix(YaO u hu st Rst)(YaO v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
 
destruct(YyX u bs tx msg fence first hu owns Runtime Hu)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
pose proof Runtime as(h1 & o1 & f1 & w1 & Ph1 & _ & Max & BsFit & TxFit & FM & MF & FH & _).
unfold Yo in Ph1,Hu;rewrite Hu in Ph1;injection Ph1 as <-.
assert(LCell:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a L;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a L)as(b & n & Xb & C);exact(Keep b n a Xb C). }
assert(Bv:List.Forall2(YaP v bs)(block_rows++[YaC])os).
{ refine(Y1W u v bs _ os 80 D _ YcgC _ Bl);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaP v tx)tx_rows fs).
{ refine(Y1W u v tx _ fs 72 D _ Yazd _ Tr);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybb v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L & W & Wide & Content) & _).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ylh u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(Yr0 v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(Yr0 v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
End QwS.

Module Qbf8.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import QayP QwS Qcb QbW Qar Qa9 QaT Qbb QaG Qae QbM Qad Qb5 Qbn.

 
Theorem Yll7 {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:
YaZ2 s bs pl rows n bo arr tx log region buf segments records zones ->
(exists hp old fresh,Yo s hp /\List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\YdC s hp(Yda(Ybp bs pl rows n log bo arr region tx)tx)(old++fresh)) ->
YjJ s bs tx buf arr.
Proof.
intros Sep(hp & old & fresh & H & B & T & G)hp' old' fresh' ix H' B' T' R' G' I'.
assert(hp'=hp)by(unfold Yo in H,H';rewrite H in H';now injection H');subst hp'.
destruct(Sep hp old fresh H B T G)as(r & Name & _ & S1 & Ready & S2 & S3 & _).
assert(ix=r).
{ apply(Ya6 s hp hp ix r(YaO s hp ix I')(YaO s hp r Ready));rewrite Name in G';now injection G'. }
subst ix.
assert(Rd:forall q,List.In q(old++fresh) ->Ybb s hp q)by(intros q Iq;exact(YaO s hp q(proj1(proj1 G q Iq)))).
assert(old'=old).
{ apply(Yr0 s hp hp bs _ old' old B' B);[intros q Iq;apply R';apply List.in_or_app;now left|intros q Iq;apply Rd;apply List.in_or_app;now left]. }
assert(fresh'=fresh).
{ apply(Yr0 s hp hp tx _ fresh' fresh T' T);[intros q Iq;apply R';apply List.in_or_app;now right|intros q Iq;apply Rd;apply List.in_or_app;now right]. }
subst old' fresh';exact(conj S1(conj S2 S3)).
Qed.
End Qbf8.

Module QaJM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae.
Import Qcb.
Import Qi4.
Import Qaq.
Import QaO.
Import Qac.
Import QbM.
Import QaG.
Import Qad.
Import QwY QOr QTr QbW Qk2 QdL QDZ QsV QPS Qzi Qix QhX QjS Qa9 QaT Qbb Qar QY QaI.

Import Qbf QwS QaR Qv9 Qbf8 QaCi Qava Qas QbA Qa4 QZ.

 
Definition Yecq {F}(s:state 64 F)bs tx buf arr(fence:word 64):Prop:=
YjJ s bs tx buf arr /\
exists hp ix,Yo s hp /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) /\
Yay s hp ix /\
forall b len,YV ix b len ->w2n b+len<=w2n fence.

Definition YB7 {F}bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):Prop:=
YZ s bs tx msg fence first owns /\
YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
Yecq s bs tx buf arr fence.

Lemma Yfug {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
YRF bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)s ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s.
Proof.
intros(Owned & hc & parts & records & zones & Dir & Snap & (Acc & Stor & Apart) & Floors & Bound & Regions & (Reads & Upper)).
split;[now apply YAW|].
split.
- apply Ye5D;exists hc,parts,records,zones.
exact(conj Dir(conj Snap(conj Acc(conj Floors(conj Bound(conj Regions Reads)))))).
- destruct Snap as(os & fs & B & T & G & _).
split;[exact(Yll7 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones Stor
(ex_intro _ hc(ex_intro _ os(ex_intro _ fs(conj(proj1 Dir)(conj B(conj T G)))))))|].
destruct(Stor hc os fs(proj1 Dir)B T G)as(ix & Name & _ & _ & Ready & _).
exists hc,ix;exact(conj(proj1 Dir)(conj Name(conj Ready(Upper ix Name Ready)))).
Qed.

Lemma Ycgi {F}(u v:state 64 F)bs tx buf arr msg fence first owns:
YZ u bs tx msg fence first owns ->
Yecq u bs tx buf arr fence ->
memaddrs v=memaddrs u ->be v=be u ->
(forall h,Yo u h ->Yo v h) ->
FLOOKUP(globals v)(Yae true)=FLOOKUP(globals u)(Yae true) ->
(forall h,Yo u h ->forall a,w2n a+8<=w2n h ->
(w2n a+8<=w2n msg+176 \/exists b len,YA b len a /\
forall c k,owns c k ->YS c k b len) ->memory v a=memory u a) ->
Yecq v bs tx buf arr fence.
Proof.
intros(hu & os & fs & ws & Hu & Al & Max & BsFit & TxFit & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _)
(P & h & st & H & Nx & Rst & Upper)D Be Hp Nt Keep.
assert(h=hu)by(unfold Yo in H,Hu;rewrite Hu in H;now injection H);subst h.
specialize(Keep hu Hu).
assert(RstV:Yay v hu st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr u v hu hu _ _ _(table_lanes st)_ Live(N.le_refl _)W eq_refl D Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YA in C;apply Keep;[lia|left;lia]. }
split;[|exists hu,st;rewrite Nt;exact(conj(Hp hu Hu)(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st).
{ apply(Ya6 v hp' hu ix st(YaO v hp' ix I')(YaO v hu st RstV)).
rewrite Nt,Nx in G';now injection G'. }
subst ix.
assert(LCell:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a[BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Keep;unfold YA in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu u hu _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- right;exists b,size;split;[exact Cell|intros c k O;exact(proj2(proj1 Gr r I)c k b size O Seg)]. }
assert(Bv:List.Forall2(YaP v bs)(block_rows++[YaC])os).
{ refine(Y1W u v bs _ os 80 D _ YcgC _ Bl);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaP v tx)tx_rows fs).
{ refine(Y1W u v tx _ fs 72 D _ Yazd _ Tr);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybb v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L & W & Wide & Content) & _).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ylh u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(Yr0 v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(Yr0 v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.

Import QzJ.
Lemma YaFA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
Yl t=Yl s ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros E(T & C & S).
destruct(Ye3P s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E(conj T C))as(T' & C').
split;[exact T'|split;[exact C'|]].
apply(Ycgi s t bs tx buf arr msg fence first owns T S).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros h H;change(Yo(Yl t)h);now rewrite E.
- exact(f_equal(fun z=>FLOOKUP(globals z)(Yae true))E).
- intros h H a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End QaJM.

Module QcFq.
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
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qjg.
Import Qas Qni QsS QaR Qv9 Qaq Qbn QbM.
Theorem Yegx {F}(s t:state 64 F)(top:word 64)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Yo s top -> (forall a,w2n a+8<=w2n top ->memory t a=memory s a) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YZ s bs tx msg fence first owns ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
YZ t bs tx msg fence first owns /\YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M D Byte Keys Htop Words Cover Tables Cat.
pose proof Tables as(hp & os & fs & ws & Hp & Al & Max & BsT & TF & FM & MT & TH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(E:top=hp)by(unfold Yo in Htop,Hp;rewrite Hp in Htop;injection Htop as E;exact(eq_sym E)). subst top. rename Words into Old.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Hp).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;right;now left).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;right;right;now left).
split.
- exact(YEO s t bs tx msg fence first hp hp owns Tables Hp Ptr Al(conj(N.le_refl _)Max)B T D Byte Old).
- apply(YjQI s t bs pl rows n bo arr tx log buf cell dir floor ceiling hp hp M Cat Hp Ptr(N.le_refl _)ltac:(lia)BsT);try assumption.
* apply Keys;right;right;right;now left.
* apply Keys;right;right;right;right;now left.
Qed.
End QcFq.

Module QauF.
Import QcXH.
Import Qh8 Qr2 QaCh Qa1R QaD.
Import Parameters.
Import Qoc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qep Qup QIh QqQ Qoq Qa1 QU QY QcP QaA Qas QbM Qad Qah Qac QN QJ Qaf QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qblq QaVb QaCi Qab QcO Quf QB8 Qew Qah QIh Qup QaK Qa1 QaQ.
Local Example dispatch_keeps_storage_name:
keeps_key(Yae true)YgW Yz=true.
Proof. vm_compute;reflexivity. Qed.

Import QcO QqQ QY.
Import Qbes Qeu QlT QZ QtA.
Import QaJM QaR QcFq QcFi.
 
Theorem YgDg {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log buf cell directory floor msg fence first owns address lo(Q:state 64 F->Prop):
let G:=YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
let Live:=YgG bs pl rows n bo arr tx log buf address msg fence first lo in
let Exit:=YbCN bs pl rows n bo arr tx log buf address msg fence first lo in
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->Live s ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->G s ->Q s ->Yce s ->
(forall x y,memory y=memory x ->Q x ->Q y) ->
(forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yo x hp ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->Q x ->Q y) ->
(forall x y,reached driver s Ybv x ->Ya x(strlit "done")(n2w 1) ->
evaluate(Ybv,x)=(None,y) ->lower<=clock y ->YbGS s x y ->~YaEe x ->G x ->Yce x ->
Q x ->Live x ->((G y /\Q y) /\Exit y) /\(Ya y(strlit "go")(n2w 0) \/Yce y /\Live y)) ->
(forall x y(op:word 8),reached driver s Yz x ->
eval x Yan=Some(ValWord(w2w op)) ->~Yer x op ->evaluate(Yz,x)=(None,y) ->
lower<=clock y ->G x ->Yce x ->Q x ->Live x ->(G y /\Q y) /\Yce y /\(~Yato x ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(G t /\Q t) /\Exit t.
Proof.
intros G Live Result Low Before After Addr LS Cover M Start QS Stack QM QH Finish Dispatch Run Cut.
apply(Ylsi s t rv lower(fun u=>G u /\Q u)Live Result
(Yxi bs pl rows n bo arr tx log buf address msg fence first lo)
(Yecn bs pl rows n bo arr tx log buf address msg fence first lo)
(fun _ L=>or_introl L)M(conj(conj(conj Start QS)Stack)LS));[| | | | | |exact Run|exact Cut].
- intros x y Frame(Gx & Qx);split;[exact(YaFA x y bs pl rows n bo arr tx log buf cell directory msg fence first floor owns Frame Gx)|].
apply(QM x y);[change(memory(Yl y)=memory(Yl x));now rewrite Frame|exact Qx].
- intros x(((hp & os & fs & ws & H & A & Max & _) & _) & _);exists hp;auto.
- intros x y hp At E H Keys Words((Tables & Catalog) & Qx).
split;[|exact(QH x y hp At E H Words(conj Tables Catalog)Qx)].
pose proof Tables as(h & os & fs & ws & Ptr & A & Max & _).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Catalog as(C & St).
destruct(Yegx x y hp bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words Cover Tables C)as(T' & C').
split;[exact T'|split;[exact C'|]].
apply(Ycgi x y bs tx buf arr msg fence first owns Tables St Dom Byte).
+ intros p P;unfold Yo;rewrite Keys by(cbn;tauto);exact P.
+ exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,x)(proj1 Mx)dispatch_keeps_storage_name _ _ E).
+ intros p P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as <-;exact(Words a L).
- intros x y At Done E Time Origin(((Gx & Qx) & Sx) & Lx).
destruct(classic(YaEe x))as[(Kind & Epi)|Other].
+ assert(Frame:forall ep,evaluate(Qep.epilogue_call,x)=(None,ep) ->Yl ep=Yl x).
{ intros ep;destruct Epi as[Clean|(w & Snap & Count)];[exact(YbcC x ep(YN _ _(proj1 M)_ _ At)Clean)|
exact(Ya6g x ep w(YN _ _(proj1 M)_ _ At)Snap Count)]. }
destruct(Ycnv x y Done Frame Kind E)as(ep & Same & Exit).
split;[|left;exact(Yatr ep y Exit)].
assert(Ry:Result y).
{ right;exists ep,y;split;[change(mapped(Yl ep));rewrite Same;exact(path_mapped _ _ _ _ M At)|].
exact(conj(Yxi bs pl rows n bo arr tx log buf address msg fence first lo x ep Same Lx)(conj Exit eq_refl)). }
split;[|exact Ry]. destruct Gx as(T & C & St).
destruct(YkSk x y bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns
(path_mapped _ _ _ _ M At)T C Done Frame Kind E)as(T' & C' & Mem).
split;[|exact(QM x y Mem Qx)].
split;[exact T'|split;[exact C'|]].
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Me:mapped ep)by(change(mapped(Yl ep));rewrite Same;exact(path_mapped _ _ _ _ M At)).
assert(K:forall k,keeps_key k(fun _=>false)YoH=true ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Key;rewrite <-(f_equal(fun st=>FLOOKUP(globals st)k)Same:FLOOKUP(globals ep)k=FLOOKUP(globals x)k).
refine(Yao k(fun _=>false)_(YoH,ep)(proj1 Me)Key _ _ Exit).
apply forallb_forall;intros item _;reflexivity. }
apply(Ycgi x y bs tx buf arr msg fence first owns T St Dom Byte).
* intros h H;unfold Yo;rewrite K by reflexivity;exact H.
* apply K;reflexivity.
* intros h H a _ _;now rewrite Mem.
+ destruct(Finish x y At Done E Time Origin Other Gx Sx Qx Lx)as((Gy & Ry) & Next).
split;[exact(conj Gy Ry)|destruct Next as[Stop|(Sy & Ly)];[now left|right;exact(conj(conj Gy Sy)Ly)]].
- intros x y op At Fetch Open E Time(((Gx & Qx) & Sx) & Lx).
destruct(Dispatch x y op At Fetch Open E Time Gx Sx Qx Lx)as(GQ & Sy & Next).
split;[exact(conj GQ Sy)|].
exact(Yech bs pl rows n bo arr tx log buf address msg fence first lo Before After x y(path_mapped _ _ _ _ M At)E Lx Next).
- intros x y op At Fetch Priced E Time(((Gx & Qx) & Sx) & Lx).
exact(YhIm x y bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After(path_mapped _ _ _ _ M At)Fetch E(proj1 Gx)Sx Lx
(fun _ No=>False_rect _(No Priced))).
Qed.
Definition Yq4 {F} msg tx(s:state 64 F):Prop:=
Ybx s msg /\YbT s tx.

Lemma Y56 {F} msg tx(x y:state 64 F):memory y=memory x ->Yq4 msg tx x ->Yq4 msg tx y.
Proof.
unfold Yq4,Ybx,YbT,Yj;intros E;now rewrite E.
Qed.

Lemma YjUp {F}(x y:state 64 F)bs tx msg fence first owns hp:
Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
YZ x bs tx msg fence first owns ->Yq4 msg tx x ->Yq4 msg tx y.
Proof.
intros Hp Keep(h & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Bound & _)(Warm & Fields).
pose proof(eq_trans(eq_sym Hp)H)as Eq;injection Eq as <-.
pose proof(w2n_lt hp).
split.
- apply(YqU x y msg ltac:(lia));[intros a[_ End];apply Keep;lia|exact Warm].
- apply(Yhg x y tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply Keep;rewrite Yq by lia;lia.
Qed.
End QauF.

Module Q9R.
Import QaR.
Import Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QcP Qas QaE Qai Qaa Qac QaQ QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb2 QaE.
Import Qb7 QbR QaA Qad QZd.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb9k QfG QbC QauF Qbn.
Definition YfSu {F} pl bo(x y:state 64 F):Prop:=
forall a,YgB pl bo a ->memory y a=memory x a.
Definition YaYl {F}(sys:state 64 F)lower pl bo:Prop:=
forall s t child,reached body sys prepared s ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
YfSu pl bo s t.

Lemma Yds3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
YZ s bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
Yo s hp ->forall a,YgB pl bo a ->w2n a+8<=w2n hp.
Proof.
intros(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit)Hp a Early.
pose proof(eq_trans(eq_sym Hp)Ptr)as Eq;injection Eq as <-.
assert(C:forall b len,Ybp bs pl rows n log bo arr(builder buf)tx b len ->w2n b+len<=w2n hp).
{ intros b len H;apply(proj2(proj2(Limit b len(or_introl(or_introl(or_introl H)))))). }
pose proof(C pl 64 ltac:(right;left;auto))as P.
pose proof(C bo 72 ltac:(right;right;right;left;left;right;left;auto))as B.
pose proof(w2n_lt hp).
destruct(YAc bs pl rows n log bo arr(builder buf)tx a ltac:(lia)ltac:(lia)Early)
as(b & len & R & (_ & End)).
pose proof(C b len R);lia.
Qed.

Theorem YftJ input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv head last ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b body sys ->Yl sys=Yl b ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->
YfSu pl bo head last ->YaYl sys lower pl bo.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Drive Kept ready t child At Ev Call Cut.
destruct(Yfno input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child
D Beacon Enter Frame Out Sys U P Time Run Prior Cell At Ev Call Cut)
as(x & y & r & Site & E & Back & (tx & log & buf & dir & floor & msg & fence & first & packet & stop & Tables & Cat) & Words).
assert(x=head)by(exact(YVj sys x head
(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Sys))
(Yn _ _ _ _ _ _ At Site)Scope));subst x.
rewrite Drive in E;injection E as _ <-.
pose proof Tables as(hp & _ & _ & _ & Ptr & _ & Top & _).
change(w2n Yy)with scratchStart in Top.
intros a H;pose proof(Yds3 head bs pl rows n bo arr tx log buf msg fence first packet stop hp(YAW head bs tx msg fence first _ Tables)Ptr a H).
change(memory(Yl t)a=memory ready a);rewrite Back.
exact(eq_trans(Kept a H)(Words a ltac:(lia))).
Qed.
End Q9R.

Module QdpW.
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
Import alignment.
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import QFQ.
Import QR6 Qac.
Import Q6C QoM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import QpX Qbq5 QbSd Qcs Qan Qa2.
Import alignment.
Import QhV QiO.
Import QacC Qbq5.
Example target_startup_checks:
forallb(YaE Yuc YZF)(functions guestAst)=true /\
forallb(YaE Yuc writer_family)(functions guestAst)=true /\
forallb(entry_ok Yd2 YbIZ)(functions guestAst)=true /\keeps_key Yd2 YbIZ YC8=true /\
excludes_site Ychw Yctd YC8=true /\YjK[]YC8=true /\YhO YC8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylwx {F}(s t u:state 64 F)p:
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
reached YC8 t p u ->Yuc p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YbYB s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct target_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yam _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ym0 YC8 t(w2n key+128)Ct _ Yuc Obs Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.
Local Lemma YlwK(p q:prog 64):Yuc(Seq p q)=Yuc(Seq p Skip).
Proof. destruct p;reflexivity. Qed.
Lemma target_action_before {F} p q(e u:state 64 F)target:
code e=Yi ->Yuc(Seq p Skip)=false ->excludes_site Yuc YZF p=true ->Yuc target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Off Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[rewrite YlwK,Off in Mark;discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 target_startup_checks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma target_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>negb(Yuc(Seq a Skip)) && excludes_site Yuc YZF a && arena_check Yye a)xs=true ->
mapped e ->Y7 e ->Yuc p=true ->reached(YOi xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(YQC e(List.app xs[YO7])))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(target_action_before YO7 YC8 e u p(proj1 M)eq_refl eq_refl Mark Path)as(t & Run & R).
destruct(Ylwx e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct target_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[H0 Good];apply andb_true_iff in H0 as[Off No];apply Bool.negb_true_iff in Off.
destruct(target_action_before a(YOi rest)e u p(proj1 M)Off No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(YP _ _ _ _ Run M)(YvL Yye YHz _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem YlwH {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->Yuc p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(Y3C start))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf2(YOi Y5M))en p u)in Tail.
destruct(target_action_before Yf2 _ en u p(proj1 M)eq_refl eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(target_spine_install Y5M mid u p ltac:(vm_compute;reflexivity)(YP _ _ _ _ Mem M)(Yyi en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y3C,YQC;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Theorem YkOY {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
forall kb,FLOOKUP(globals(Y3C start))Yd2=Some(ValWord kb) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\w2n kb+128<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Yuc(Seq(Yk2 key 24)(YaeH key))=true)by(unfold Yuc;apply existsb_exists;exists key;auto).
intros kb InitKey.
destruct(YlwH start u _ M B Chosen Reach)as(kb0 & _ & _ & K0 & _ & base & H0 & Below & _).
rewrite InitKey in K0;injection K0 as <-.
unfold Yo in H;rewrite H in H0;injection H0 as <-.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|exact Below].
Qed.

Import QbvY Qpo Qfa Qah.
Theorem YluJ {F}(start s:state 64 F)key cell:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)s ->
List.In key Ytp ->FLOOKUP(globals s)key=Some(ValWord cell) ->
forall kb,FLOOKUP(globals(Y3C start))Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n cell.
Proof.
intros M Base Site K Bind kb Init.
destruct(Ydb6 start s(proj1 M)Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(YkOY start u v key ret K M Base At Run kb Init)as(ptr & Ptr & L).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),
(f_equal(@globals 64 F)Frame:globals last=globals v),Ptr in Bind.
injection Bind as <-;exact L.
Qed.
End QdpW.

Module Qb2U.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import QbP Qlb Qs0 QT Qah Qau QR6 Qax QaU Qaj Qct Qba QacC Qbk Qbi Qa0 QbY QcS QQ Qab Qaf Qao QJ Qfj QaS QbG QbB Qaa Q6C QiO QN QG Qjv Qez Qc0 Qad Qam Qav Qaw Qben.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YO1(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "decode_host_input")
|_=>false end.
Example input_key_marks:
forallb(YaE YO1 YZF)(functions guestAst)=true /\
forallb(YaE YO1 writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiD1 {F}(s t u:state 64 F)p:
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
reached YC8 t p u ->YO1 p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YbYB s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yam _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ym0 YC8 t(w2n key+128)Ct _ YO1(proj2 input_key_marks)Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma YaWe {F} p q(e u:state 64 F)target:
code e=Yi ->excludes_site YO1 YZF p=true ->YO1 target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 input_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma Yjfj {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YO1 YZF a && arena_check Yye a)xs=true ->
mapped e ->Y7 e ->YO1 p=true ->reached(YOi xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(YQC e(List.app xs[YO7])))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YaWe YO7 YC8 e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(YiD1 e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YaWe a(YOi rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(YP _ _ _ _ Run M)(YvL Yye YHz _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yje9 {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YO1 p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(Y3C start))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf2(YOi Y5M))en p u)in Tail.
destruct(YaWe Yf2 _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(Yjfj Y5M mid u p ltac:(vm_compute;reflexivity)(YP _ _ _ _ Mem M)(Yyi en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y3C,YQC;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qb2U.

Module QCm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QfP QaB QaPJ Qb2U QEd QaGT Qb2 QcJ QbR Qb0 QY QT Qah QU Qa6A Qa6E Qa31 QbH Qau QR6 Qan QZ Qaj Qa2T QaN Qba Qa9u QboS QbbR QbGh Qa1N QacC Qbk Qbi Qapx Qaq4 Qbc3 Qdj QboR QbY QaZ Qbz QkY Qbc2 QbaH QQ Qab Qai QdB Qahh QaY Qaf QaVV Qav2 QJ QaS Qa33 QiO QN QbyO QboT Qb18 QboU QbtC Qbv0 Qbv1 Qih QG Qad QayH Qgq Qav Q6N Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition YKG {F}(start:state 64 F)(si:word 64):=
forall kb,FLOOKUP(globals(Y3C start))Yd2=Some(ValWord kb) ->w2n kb+128<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
exists si pl fin key b,YKG start si /\reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Yal2(memory b)pl /\Y7B b pl fin /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split.
{ intros kb Kb;destruct(Yje9 start d Ygc M Base eq_refl At)as(k0 & _ & _ & K & _ & lim & Hlim & Fits).
rewrite Kb in K;injection K as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcUG input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YbmH(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.

Qed.

Local Lemma initialized_setup_key_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl(fin bs:word 64),YKG start si /\Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n YF<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\YaG(w2n fin)(globals u) /\Yal2(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YcBf z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YbmH(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.

Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->
reached QG.entry_call start goal t ->Ya t(strlit "si")si ->
exists b,reached QG.entry_call start base b /\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(Ye9 _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite <- (Yre _ _ _ _ _ _ _ U Frame(YN _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem YlHl input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YnQ s ->Ya s(strlit "si")si ->YKG start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st & Reach & Route).
destruct(YaOH input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(YaBw st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yzu t ->Ya t(strlit "si")si ->YKG start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(Ye9 _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=Yi)by exact(YN _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
rewrite(Yre _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yam5 _ _ _ _ _ Alloc);reflexivity. }

unfold Ya in S;rewrite SiT in S.
destruct(Ye9 _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(YK1,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbI _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(YlHl input ctxt s0 k v si D At S).
Qed.
Theorem YjYa input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YF<=w2n pl /\YKG start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached Yjd en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YdAB input ctxt s0 k en lower D U P ltac:(pose proof(YaH _ _ _ _ Path);lia)Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _).
destruct(ProofBatch0075.Qa9u.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(Ye9 _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhm _ _ _ V)as(w & ->);destruct(YJV en(strlit "si")0 w V)as(ptr & B & W);unfold Ya in B;rewrite Si in B;injection B as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
split;[lia|].
intros ws H;specialize(Digit ws H);lia.
Qed.
Local Opaque evaluate Yi guestAst.

Theorem YazN input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YF<=w2n pl /\YKG start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(Ye9 _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(YLz _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YjYa input ctxt s0 k lower out pl D U P Visit).
- pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia.
- unfold Ya in *;rewrite <-Keep;exact Pl.
Qed.
End QCm.

Module Qa5r.
Import QT Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf Qad QJ Qac QN QG QQ Qaj Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qpo QbvY QpX Qc1 QR6 QacC Q6C QcVQ Qdq Qdj QiM Qvn QaBA QaDp QdpW QCm Qih Qau.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition YclD {F}(head:state 64 F)(a:word 64):=
(forall ws,FLOOKUP(globals head)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall kb,FLOOKUP(globals head)Yd2=Some(ValWord kb) ->w2n kb+128<=w2n a).

Local Definition Yf1D(p:prog 64):=match p with
| panLang.Call _ f _=>bool_decide(f=strlit "state_fresh_tx")
| _=>false end.
Local Example fresh_observed:Yave Yf1D=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YcDh input ctxt s0 k sys p head a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys p head ->
(YclD head a <->Yho start a /\YKG start a).
Proof.
intros D start Sys Path.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & _ & _ & Init & Ksys & _).
destruct(YaxG start sys Yf1D Qc1.fresh_tx_call M Base(YGk _ _ D)fresh_observed eq_refl Fresh)
as(ws & Hp & Wsys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
pose proof(YN _ _(proj1 M)_ _ Sys)as C.
assert(Key:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _ C Keep Path));exact Ksys. }
assert(Work:FLOOKUP(globals head)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _ C
(eq_refl:keeps_key Yg3 YJm body=true)Path));exact Wsys. }
split;intros(W & K);split;intros x X.
- unfold Yo in Hp,X;rewrite Hp in X;injection X as <-;exact(W _ Work).
- rewrite Init in X;injection X as <-;exact(K _ Key).
- rewrite Work in X;injection X as <-;exact(W _ Hp).
- rewrite Key in X;injection X as <-;exact(K _ Init).
Qed.

Theorem YjhE input ctxt s0 k sys p head key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys p head ->
List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
YclD head cell.
Proof.
intros D start Site Path K Bind.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
apply(proj2(YcDh input ctxt s0 k sys p head cell D Site Path)).
split;[|exact(YluJ start sys key cell M Base Site K Bind)].
destruct(Ydb6 start sys(proj1 M)Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(YgVR start u v key ret K M Base(YGk _ _ D)At Run)as(ptr & Ptr & L).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),
(f_equal(@globals 64 _)Frame:globals last=globals v),Ptr in Bind.
injection Bind as <-;exact L.
Qed.
End Qa5r.

Module QaMV.
Import Qa5r.
Import Qaq.
Import QaR.
Import Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QcP Qas QaE Qai Qaa Qac QaQ QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb2 QaE.
Import Qb7 QbR QaA Qad QZd.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb9k QfG QbC QauF Qbn.
Import Qcs Qan Q9R.

 
Definition YaGP {F}(head:state 64 F) (bs pl bo a:word 64):Prop:=
YgB pl bo a \/
(w2n a+16<=w2n pl /\w2n a+8<=w2n bs /\w2n YF<=w2n a /\
YclD head a /\
forall nib,FLOOKUP(globals head)YaD=Some(ValWord nib) ->w2n nib+64<=w2n a).

Lemma Ybeb {F}(head:state 64 F)bs pl rows n log bo arr region tx a:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->YaGP head bs pl bo a ->
exists b len,Ybp bs pl rows n log bo arr region tx b len /\YA b len a.
Proof.
intros P B[E|(_ & End & Low & _)].
- exact(YAc bs pl rows n log bo arr region tx a P B E).
- exists(n2w 88:word 64),(w2n bs+80-88);split.
+ right;right;right;right;right;split;reflexivity.
+ unfold YA;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YF)by(vm_compute;discriminate);lia.
Qed.

Lemma YcOX {F}(head s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
YZ s bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
Yo s hp ->forall a,YaGP head bs pl bo a ->w2n a+8<=w2n hp.
Proof.
intros Group H a[E|[L _]].
- exact(Yds3 s bs pl rows n bo arr tx log buf msg fence first packet stop hp Group H a E).
- destruct Group as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
pose proof(proj2(proj2(Limit pl 64 ltac:(left;left;left;right;left;auto))))as P;lia.
Qed.
End QaMV.

Module Qbb7.
Import QaR.
Import Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QcP Qas QaE Qai Qaa Qac QaQ QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb2 QaE.
Import Qb7 QbR QaA Qad QZd.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb9k QfG QbC QauF Qbn.
Import Q9R QaMV.

Definition driver_orders {F} bs pl bo msg tx(head s:state 64 F):Prop:=
Yq4 msg tx s /\
forall a,YaGP head bs pl bo a -> memory s a=memory head a.




Lemma YclB {F} bs pl bo msg tx(head x y:state 64 F):
memory y=memory x ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros E(Q & K);split;[exact(Y56 msg tx x y E Q)|].
intros a H;rewrite E;exact(K a H).
Qed.
Lemma YbX8 {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
let owns:=Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
YZ x bs tx msg fence first owns ->
driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros owns Hp Keep G(Q & K);split;[exact(YjUp x y bs tx msg fence first owns hp Hp Keep G Q)|].
intros a H;exact(eq_trans(Keep a(YcOX head x bs pl rows n bo arr tx log buf msg fence first packet stop hp G Hp a H))(K a H)).
Qed.
End Qbb7.

Module Qbls.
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
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QkQ QaR QnD.
Theorem YkJ5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop):
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YZ s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaP s(owner_record o bs tx msg)row r ->Ybb s hp r ->
YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Cover(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yv r))by(congruence).
pose proof(Yu7 s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(Ya07 s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base & Width & Wide & Rep);apply(Ylh s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yb9T s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept & W).
split;[|split;[exact W|intros a High;apply Writes;intros(b & len & Seg & Lo & Hi);destruct Ready as(Base & Width & Wide & Rep);destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End);lia]];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxR:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Yne s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.

Theorem YbxN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop):
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YZ s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaP s(owner_record o bs tx msg)row r ->Ybb s hp r ->
YCd s r) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Cover Group Member Slot M T Run Links.
apply(YkJ5 s t bs pl rows n bo arr tx log builder msg fence first o row tab ret owns Cover Group Member Slot M T Run).
intros Ok hp r Ptr Binding Ready.
pose proof Binding as((_ & Field) & _);rewrite Slot in Field;injection Field as Addr.
assert(Arg:Ya s(strlit "t")(Yv r))by(congruence).
exact(proj1(Yadt s t hp r ret Ready(Links Ok hp r Ptr Binding Ready)(proj1 M)Arg Run)).
Qed.
End Qbls.

Module QcFr.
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
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ Qbm QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Local Opaque evaluate Yi.
Theorem YeKB {F}(s t:state 64 F)hp tx old fresh owns r spec ret:
YcS s hp owns(old++fresh) ->List.NoDup(map Yv(old++fresh)) ->
List.Forall2(YaP s tx)tx_rows fresh ->List.In r fresh ->List.In spec tx_rows ->
YaP s tx spec r ->~List.In(record_offset spec)[8;24;40;56] ->
(forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv q)) ->Yay s hp q) ->
owns tx 72 ->w2n tx+72<=dimword 64 ->code s=Yi ->Ya s(strlit "t")(Yv r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yj t tx i=Word(Yv q)) ->Yay t hp q.
Proof.
intros Group ND Bind In Spec Binding Mutable Strong Own Fit C Arg Run q Q Case.
assert(R:List.In r(old++fresh))by(apply in_or_app;now right).
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(Yu7 s t r hp ret Ready C Arg Run)as Writes.
assert(Keep:forall i,List.In i[8;24;40;56] ->Yj t tx i=Yj s tx i).
{ intros i I;unfold Yj;apply Writes;apply(YazG r tx 72).
- intros b len d size[-> ->]Reg;exact(Apart tx 72 d size Own Reg).
- destruct I as[<-|[<-|[<-|[<-|[]]]]];unfold YA;rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
assert(Pre:List.In q old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv q)).
{ destruct Case as[I|(i & I & Slot)];[now left|right;exists i;rewrite <-Keep by exact I;auto]. }
rewrite map_app in ND.
assert(Ne:Yv r<>Yv q).
{ intros Eq;destruct Pre as[I|(i & I & Slot)].
- apply(NoDup_app_disj(map Yv old)(map Yv fresh)ND(Yv q));[now apply in_map|rewrite <-Eq;now apply in_map].
- pose proof(NoDup_app_remove_l _ _ ND)as Fnd.
rewrite <-(YcgQ s tx tx_rows fresh Bind)in Fnd.
pose proof Binding as((_ & At) & _).
assert(L:List.In i(map record_offset tx_rows))by(destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;tauto).
assert(E:record_offset spec=i).
{ apply(YfRg(YaQT s tx)(map record_offset tx_rows)_ _ Fnd(in_map _ _ _ Spec)L).
unfold YaQT;now rewrite At,Slot. }
apply Mutable;now rewrite E. }
destruct(Strong q Q Pre)as(Base & Width & Wide & Live).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yfr s t hp hp _ _ _(table_lanes q)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Reg Cell;apply Writes;apply(YazG r b n a);[|exact Cell].
intros d sz p m[-> ->]Seg;exact(proj2 Group r q R Q Ne b n p m Reg Seg).
Qed.
End QcFr.

Module QcFs.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QU QiI QdJ QkQ Qjo QaG QbM QjO Qc4 QlH QjS Qa4 Qad Qaq Qar Qbx QQ QN QT Qaf QJ ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example delete_catalog_keys_checked:
forallb delete_keeps[strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yens {F}(s t:state 64 F)hp dir segments records zones r index bs tx members ceiling ret:
mapped s ->YcF s hp dir segments records zones ->
Y2S s hp dir segments records zones ceiling ->
Ytz segments records zones r ->List.In r members ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
Yay s hp index ->Yat(YLc bs tx members)index ->
Ybb s hp r ->Ya s(strlit "t")(Yv r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YcF t hp dir segments records zones /\Yay t hp index /\
FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv index)) /\
Y2S t hp dir segments records zones ceiling.
Proof.
intros M Dir Reads Sep Member Name Ready Protect Live Arg Run.
pose proof(Yu7 s t r hp ret Live(proj1 M)Arg Run)as Writes.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k[strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof delete_catalog_keys_checked as K;rewrite forallb_forall in K;specialize(K k I).
apply Bool.andb_true_iff in K as(Closed & Body);exact(Yao _ _ Closed(_,s)(proj1 M)Body _ _ Run). }
pose proof Dir as(P & N & Floor & Bounds & Table & Cat).
assert(Ptr:Yo t hp).
{ unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact P. }
assert(Keep:forall p n,Yea s hp dir segments records zones p n ->forall a,YA p n a ->memory t a=memory s a).
{ intros p n Piece a[Lo Hi];apply Writes;intros(b & len & Seg & L & U).
destruct(Sep b len Seg)as(Cov & Ra & Za).
pose proof(YA7 s hp dir segments records zones b len Cat Cov Ra Za p n Piece);unfold YS in *;lia. }
assert(Ix:Yay t hp index).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes index)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros p n a Piece[Lo Hi];apply Writes;intros(b & len & Seg & Lw & Up).
assert(B:YLc bs tx members b len)by(right;right;exists r;auto).
pose proof(Protect b len p n B Piece);unfold YS in *;lia. }
assert(K:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))by(apply Keys;right;now left).
split.
- exact(YoN s t hp hp dir segments segments records zones Dir M Dom Byte Ptr(N.le_refl _)(or_introl eq_refl)(Keys _(or_introl eq_refl))Keep).
- split;[exact Ix|split;[now rewrite K|]].
exact(Yacm s t hp hp dir segments segments records zones ceiling index Dir Reads Keep Name K Ready Ix).
Qed.
End QcFs.

Module QcXM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds QcD.
Import QQ7 QFL QaPP.
Import QaIe QaO2 QaRK QAu QP0.
Import QnD Qk2 QaQm QNv QsH QmM.
Import Qcd Qln Qjo QzM Qh2 QDY Qgn.

 




Lemma Yhkx:ordinary_or_raise truncate_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YlDt {F}(P:state 64 F->Prop):
(forall x u,P x ->evaluate(truncate_body,dec_clock x)=(None,u) ->P u) ->
forall s t,P s ->evaluate(YRj,s)=(None,t) ->P t.
Proof.
intros Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t Ps E;change(evaluate(While YLK truncate_body,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s YLK)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[|injection E as <-;exact Ps];destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(truncate_body,dec_clock s))as[[o|]u]eqn:B.
- pose proof(Ywh truncate_body Yhkx _ _ _ B)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ B)as Used;cbn[dec_clock set_clock clock]in Used;exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u Ps B)E).
Qed.

Theorem Yddq {F}(s t:state 64 F)hp r ret:
mapped s ->Ya s(strlit "t")(Yv r) ->YaM s hp r ->
evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
YaM t hp r /\Yva(YCM r)(memory s)(memory t) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M T Row Run.
assert(Sh:exists sh e q,Yh guestFn_htab_truncate=Dec(strlit "stride")sh e(Seq YRj(panLang.Return q)))by(do 3 eexists;reflexivity).
destruct Sh as(sh & e & q & Sh);rewrite Sh in Run.
destruct(Ybp8 _ _ _ _ _ _ _ Run ltac:(discriminate))as(val & u & _ & _ & Body & ->).
set(s1:=set_var(strlit "stride")val s)in Body.
destruct(YKd _ _ _ _ _ Body)as[Loop|(m & Loop & Ret)].
{ exfalso;change(evaluate(While YLK truncate_body,s1)=(Some(panSem.Return ret),u))in Loop.
exact(Ybvo _ _(Ywh truncate_body Yhkx)_ _ _ Loop). }
pose(P:=fun y:state 64 F=>mapped y /\Ya y(strlit "t")(Yv r) /\YaM y hp r /\
Yva(YCM r)(memory s)(memory y) /\memaddrs y=memaddrs s /\be y=be s).
assert(P1:P s1).
{ refine(conj M(conj _(conj(Yhs s s1 hp r eq_refl eq_refl eq_refl Row)(conj(fun a _=>eq_refl)(conj eq_refl eq_refl))))).
unfold s1,Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact T. }
assert(Step:forall y z,P y ->evaluate(truncate_body,dec_clock y)=(None,z) ->P z).
{ intros y z(My & Ty & Ry & Wy & Dy & By)B.
assert(Rd:YaM(dec_clock y)hp r)by(apply(YhL y _ hp r);[unfold Yl,dec_clock;destruct y;reflexivity|exact Ry]).
destruct(YffL(dec_clock y)z hp r My Ty Rd B)as(Loc & Rz).
destruct(YceT(dec_clock y)z(proj1 My)B)as(_ & ret' & (args & ls & sh' & en & last & Lookup & At & Vars & Del & End & Tab) & _).
destruct(YhL _ en hp r At Rd)as(Ready & _).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code(dec_clock y));exact(proj1 My)).
pose proof(Yu7 en last r hp ret' Ready Code(Tab _ Ty)Del)as Wd.
destruct(evaluate_invariants _ _ _ _ B)as(Dz & _ & Bz & _).
split;[exact(YP _ _ _ _ B My)|split;[unfold Ya;rewrite Loc;exact Ty|split;[exact Rz|split]]].
- intros a Na;rewrite(f_equal(@memory 64 F)End:memory z=memory last),(Wd a Na).
rewrite(f_equal(@memory 64 F)At:memory en=memory(dec_clock y));exact(Wy a Na).
- split;[rewrite Dz;exact Dy|rewrite Bz;exact By]. }
pose proof(YlDt P Step s1 m P1 Loop)as(_ & _ & Rm & Wm & Dm & Bm).
destruct(YaoR _ _ _ _ Ret)as(Mu & _).
destruct(evaluate_invariants _ _ _ _ Ret)as(Du & _ & Bu & _).
split;[|split;[|split]].
- apply(Yhs m _ hp r);[exact Mu|exact Du|exact Bu|exact Rm].
- intros a Na;change(memory u a=memory s a);rewrite Mu;exact(Wm a Na).
- change(memaddrs u=memaddrs s);rewrite Du;exact Dm.
- change(be u=be s);rewrite Bu;exact Bm.
Qed.

 
Theorem Yhks {F}(s t:state 64 F)hp owns prefix r suffix ret:
let members:=prefix++r::suffix in
mapped s ->Ya s(strlit "t")(Yv r) ->YaM s hp r ->
YcS s hp owns members ->List.NoDup(map Yv members) ->
evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
YcS t hp owns members /\YaM t hp r /\memaddrs t=memaddrs s /\be t=be s /\
forall b n a,owns b n ->YA b n a ->memory t a=memory s a.
Proof.
intros members M T Row Group Unique Run.
destruct(Yddq s t hp r ret M T Row Run)as(Rt & W & D & B).
pose proof Rt as((_ & _ & _ & Rep) & _).
destruct(Yb9T s t hp owns prefix r suffix Group Unique D B W Rep)as(G & Keep).
exact(conj G(conj Rt(conj D(conj B Keep)))).
Qed.
End QcXM.

Module QcFt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds QcD.
Import QQ7 QFL QaPP.
Import QaIe QaO2 QaRK QAu QP0.
Import QnD Qk2 QaQm QNv QsH QmM.
Import QcXM Qcd QeE Q9z Qgn Qav QzJ Qln Qjo QY QoZ QU Qah Qv2 QsJ QjO QjS.

 

Lemma Yd2S {F}(s u:state 64 F)child ti ni tab:
code s=Yi ->Ya s(strlit "child")child ->Yj s child ti=panSem.Word tab ->
evaluate(YT1 ti ni,s)=(None,u) ->
exists en z v,Ya en(strlit "t")tab /\Yl en=Yl s /\
evaluate(Yh guestFn_htab_truncate,en)=(Some(panSem.Return v),z) /\u=set_locals(locals s)z.
Proof.
intros C Child T E.
unfold YT1 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try discriminate E.
cbn[extra.OPT_MMAP]in A.
destruct(eval s(Ykx ti))as[table_value|]eqn:Tv in A;try discriminate A.
destruct(eval s(Ykx ni))as[saved_value|]eqn:Nv in A;try discriminate A;injection A as <-.
assert(Ev:table_value=ValWord tab).
{ change(eval s(panLang.Load One(QU.increment(strlit "child") (n2w ti)))=Some table_value)in Tv;cbn[eval]in Tv;rewrite(Ybc s _ _(n2w ti)Child)in Tv.
cbn[ValWord is_wf_shape mem_load mem_load_f]in Tv;destruct(classical_dec _)in Tv;try discriminate Tv.
unfold Yj in T;rewrite T in Tv;injection Tv as <-;reflexivity. }
subst table_value.
assert(Fn:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(clock s=?0)eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
lazymatch type of E with context[evaluate(?p,entry)]=>destruct(evaluate(p,entry))as[[r|]z]eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct(negb _)in E;try discriminate E;injection E as <-.
exists entry,z,v;split;[reflexivity|split;[reflexivity|split;[exact B|reflexivity]]].
Qed.

Theorem YgXS {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->Ya e(strlit "child")child ->
YcS e hp owns members ->List.NoDup(map Yv members) ->
List.In rA members ->List.In rK members ->Yv rA<>Yv rK ->
YaM e hp rA ->YaM e hp rK ->
Yj e child 168=panSem.Word(Yv rA) ->Yj e child 176=panSem.Word(Yv rK) ->
~YCM rA(child+n2w 176)%w ->
evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
YcS t hp owns members /\YaM t hp rA /\YaM t hp rK /\
memaddrs t=memaddrs e /\be t=be e /\
(forall b n a,owns b n ->YA b n a ->memory t a=memory e a) /\
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
Proof.
intros M Ch G U IA IK Ne RA RK SA SK Keep176 Run.
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))access_keys k In)as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qah.Yao k Yd6R Closed(_,e)(proj1 M)Checked _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
pose proof(proj2 G rK rA IK IA(fun E=>Ne(eq_sym E)))as ApKA.
rewrite child_access_shape in Run.
destruct(YKd _ _ _ _ _ Run)as[R1|(u & R1 & R2)].
{ destruct(YbI _ _ _ _ _ R1 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(Yd2S e u child 168 264 _(proj1 M)Ch SA R1)as(en1 & z1 & v1 & T1 & Fr1 & Run1 & ->).
assert(M1:mapped en1)by(change(mapped(Yl en1));rewrite Fr1;exact M).
assert(RA1:YaM en1 hp rA)by exact(YhL e en1 hp rA Fr1 RA).
assert(RK1:YaM en1 hp rK)by exact(YhL e en1 hp rK Fr1 RK).
assert(G1:YcS en1 hp owns members)by exact(YWJ e en1 hp owns members Fr1 G).
destruct(Yddq en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_ & W1 & _ & _).
destruct(in_split _ _ IA)as(pa & sa & EA).
rewrite EA in G1,U.
destruct(Yhks en1 z1 hp owns pa rA sa v1 M1 T1 RA1 G1 U Run1)as(Gz1 & RAz & Dz1 & Bz1 & Kz1).
rewrite <-EA in Gz1,U.
pose proof(YbR0 en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in *.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yl en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yj u child 176=panSem.Word(Yv rK)).
{ unfold Yj in *;change(memory z1(child+n2w 176)%w=panSem.Word(Yv rK)).
rewrite(W1 _ Keep176);change(memory(Yl en1)(child+n2w 176)%w=panSem.Word(Yv rK));rewrite Fr1;exact SK. }
destruct(YKd _ _ _ _ _ R2)as[R3|(w & R3 & R4)].
{ destruct(YbI _ _ _ _ _ R3 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(Yd2S u w child 176 272 _ Cu Ch SKu R3)as(en2 & z2 & v2 & T2 & Fr2 & Run2 & ->).
assert(M2:mapped en2)by(change(mapped(Yl en2));rewrite Fr2;exact(YP _ _ _ _ Run1 M1)).
assert(Fu:Yl u=Yl z1)by reflexivity.
assert(RK2:YaM en2 hp rK)by exact(YhL u en2 hp rK Fr2(YhL z1 u hp rK Fu RKz)).
assert(RA2:YaM en2 hp rA)by exact(YhL u en2 hp rA Fr2(YhL z1 u hp rA Fu RAz)).
assert(G2:YcS en2 hp owns members)by exact(YWJ u en2 hp owns members Fr2(YWJ z1 u hp owns members Fu Gz1)).
destruct(Yddq en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_ & W2 & _ & _).
destruct(in_split _ _ IK)as(pk & sk & EK).
rewrite EK in G2,U.
destruct(Yhks en2 z2 hp owns pk rK sk v2 M2 T2 RK2 G2 U Run2)as(Gz2 & RKz2 & Dz2 & Bz2 & Kz2).
rewrite <-EK in Gz2,U.
pose proof(YbR0 en2 z2 hp rK rA RA2 ApKA Dz2 Bz2 W2)as RAz2.
set(w:=set_locals(locals u)z2)in *.
assert(Ft:Yl t=Yl w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _ <-;reflexivity. }
assert(Fw:Yl w=Yl z2)by reflexivity.
rewrite Fw in Ft.
split;[exact(YWJ z2 t hp owns members Ft Gz2)|].
split;[exact(YhL z2 t hp rA Ft RAz2)|].
split;[exact(YhL z2 t hp rK Ft RKz2)|].
split;[exact Dom|split;[exact Byt|split;[|exact Keys]]].
intros b n a O C.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(Kz2 b n a O C).
change(memory(Yl en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(Kz1 b n a O C).
change(memory(Yl en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.

 



 
Theorem YgXT {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->Ya e(strlit "child")child ->
YcS e hp owns members ->
List.In rA members ->List.In rK members ->Yv rA<>Yv rK ->
YaM e hp rA ->YaM e hp rK ->
Yj e child 168=panSem.Word(Yv rA) ->Yj e child 176=panSem.Word(Yv rK) ->
~YCM rA(child+n2w 176)%w ->
evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
Yva(fun a=>YCM rA a \/YCM rK a)(memory e)(memory t).
Proof.
intros M Ch G IA IK Ne RA RK SA SK Keep176 Run.
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
rewrite child_access_shape in Run.
destruct(YKd _ _ _ _ _ Run)as[R1|(u & R1 & R2)].
{ destruct(YbI _ _ _ _ _ R1 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(Yd2S e u child 168 264 _(proj1 M)Ch SA R1)as(en1 & z1 & v1 & T1 & Fr1 & Run1 & ->).
assert(M1:mapped en1)by(change(mapped(Yl en1));rewrite Fr1;exact M).
assert(RA1:YaM en1 hp rA)by exact(YhL e en1 hp rA Fr1 RA).
assert(RK1:YaM en1 hp rK)by exact(YhL e en1 hp rK Fr1 RK).
destruct(Yddq en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_ & W1 & Dz1 & Bz1).
pose proof(YbR0 en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in *.
assert(Fu:Yl u=Yl z1)by reflexivity.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yl en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yj u child 176=panSem.Word(Yv rK)).
{ unfold Yj in *;change(memory z1(child+n2w 176)%w=panSem.Word(Yv rK)).
rewrite(W1 _ Keep176);change(memory(Yl en1)(child+n2w 176)%w=panSem.Word(Yv rK));rewrite Fr1;exact SK. }
destruct(YKd _ _ _ _ _ R2)as[R3|(w & R3 & R4)].
{ destruct(YbI _ _ _ _ _ R3 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(Yd2S u w child 176 272 _ Cu Ch SKu R3)as(en2 & z2 & v2 & T2 & Fr2 & Run2 & ->).
assert(M2:mapped en2)by(change(mapped(Yl en2));rewrite Fr2;exact(YP _ _ _ _ Run1 M1)).
assert(RK2:YaM en2 hp rK)by exact(YhL u en2 hp rK Fr2(YhL z1 u hp rK Fu RKz)).
destruct(Yddq en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_ & W2 & _ & _).
set(w:=set_locals(locals u)z2)in *.
assert(Ft:Yl t=Yl w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _ <-;reflexivity. }
intros a Na.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(W2 a(fun X=>Na(or_intror X))).
change(memory(Yl en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(W1 a(fun X=>Na(or_introl X))).
change(memory(Yl en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
End QcFt.

Module QmP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YOw {F}(s:state 64 F)hp r c k:Ybb s hp r ->YV r c k ->w2n c+k<=w2n hp.
Proof.
intros(_ & _ & Wide & (_ & _ & _ & _ & End & pos & next & live & slots & Lay & _))Seg.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold YV,YJE,Ytq in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qar.table_stride in *;lia.
Qed.

Lemma Yf35 {F}(s t:state 64 F)hp owns rows:
YcS s hp owns rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YcS t hp owns rows.
Proof.
intros[All Peers]Dom Be Keep;split;[|exact Peers].
intros r I;destruct(All r I)as(Ready & Apart);split;[|exact Apart].
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Be).
intros b n a Seg(Lo & Hi);apply Keep;pose proof(YOw s hp r b n Ready Seg);lia.
Qed.

Lemma Ycz4 {F}(s t:state 64 F)(base:word 64)rows items(bound:N):
(forall row,List.In row rows ->record_offset row+8<=bound) ->w2n base+bound<=dimword 64 ->
memaddrs t=memaddrs s ->(forall a,w2n base<=w2n a ->w2n a+8<=w2n base+bound ->memory t a=memory s a) ->
List.Forall2(YaP s base)rows items ->List.Forall2(YaP t base)rows items.
Proof.
intros Off Room Dom Keep R;induction R as[|row item rs its((D & V) & Sz & St)Rest IH];constructor.
- split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact V| |]]|exact(conj Sz St)].
+ rewrite Yq by(pose proof(Off row(or_introl eq_refl));lia);lia.
+ rewrite Yq by(pose proof(Off row(or_introl eq_refl));lia);pose proof(Off row(or_introl eq_refl));lia.
- apply IH;intros r In;exact(Off r(or_intror In)).
Qed.

Theorem Yiz {F}(s t:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
YZ t bs tx msg fence first owns.
Proof.
intros(hp & old & fresh & warm & Hp & Al & Lim & O1 & O2 & O3 & O4 & O5 & Bs & Ts & Rb & Rt & Rm & G & Nd & Own)Dom Be Keys Keep.
assert(SS:w2n Yy=scratchStart)by(rewrite YD0,Yc8q;reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yo;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf35 s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Ycz4 s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Ycz4 s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Ycz4 s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.




 
End QmP.

Module Qayq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds QcD.
Import QQ7 QFL QaPP.
Import QaIe QaO2 QaRK QAu QP0.
Import QnD Qk2 QaQm QNv QsH QmM.
Import QcFt QcXM Qcd QeE QzM Qjo QME Qbm Qcq QbC Qv9 QqU Qfn QmD QdL QzJ QaR QjS QjO Qar Qaq Qa9 QaA Qas Qb5 Qbn Qbb QaT QbA QaL QZ Qa4 QY QaI QaO QH5 QmP Qap Qae.
Import Parameters.
Import Qcj QcK.

 

Lemma YaBp {F}(s:state 64 F)hp(small big:word 64->N->Prop)rs:
(forall b n,small b n ->big b n) ->YcS s hp big rs ->YcS s hp small rs.
Proof.
intros Sub(Each & Pair);split;[|exact Pair].
intros r In;destruct(Each r In)as(Rd & Ap);split;[exact Rd|].
intros b n c k Sm Seg;exact(Ap b n c k(Sub b n Sm)Seg).
Qed.

Lemma Yhss(m m':YxR)rA rK q:
Yva(fun a=>YCM rA a \/YCM rK a)m m' ->
Yat(YV rA)q ->Yat(YV rK)q ->
forall b len cell,YV q b len ->YA b len cell ->m' cell=m cell.
Proof.
intros W ApA ApK b len cell Sq Cq;apply W;intros[(c & k & Sa & Ca)|(c & k & Sk & Ck)].
- pose proof(ApA c k b len Sa Sq)as X;unfold YS,YA in *;lia.
- pose proof(ApK c k b len Sk Sq)as X;unfold YS,YA in *;lia.
Qed.

Lemma Yctl(l:list table_instance)x y:
List.NoDup(map Yv l) ->List.In x l ->List.In y l ->Yv x=Yv y ->x=y.
Proof.
induction l as[|h tl IH];intros U Ix Iy E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct Ix as[<-|Ix],Iy as[<-|Iy];auto.
- exfalso;apply Nh;rewrite E;apply in_map;exact Iy.
- exfalso;apply Nh;rewrite <-E;apply in_map;exact Ix.
Qed.

Lemma Ygr3(pre:list table_instance)a b:
List.NoDup(map Yv(pre++[a;b])) ->Yv a<>Yv b.
Proof.
intros U E;rewrite map_app in U;apply NoDup_app_remove_l in U;cbn in U.
inversion U as[|? ? Na _];subst;apply Na;rewrite E;left;reflexivity.
Qed.

Lemma YadE(l1 l2:list table_instance)x y:
List.NoDup(map Yv(l1++l2)) ->List.In x l1 ->List.In y l2 ->Yv x<>Yv y.
Proof.
induction l1 as[|h tl IH];intros U I1 I2 E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct I1 as[<-|I1].
- apply Nh;rewrite E;rewrite map_app;apply in_or_app;right;apply in_map;exact I2.
- exact(IH Ut I1 I2 E).
Qed.




 
Lemma Yf0w {F}(s:state 64 F)hp r child:
YG child ->Ybb s hp r ->w2n hp<=w2n Yy ->~YCM r(child+n2w 176)%w.
Proof.
intros(Lo & Hi & _)Rd Lim(c & k & Sg & C1 & C2).
pose proof(YOw s hp r c k Rd Sg)as Below.
pose proof Yb2C as LS.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Fit:w2n child+176<dimword 64)by(unfold scratchEnd in Hi;lia).
rewrite Yq in C1,C2 by exact Fit.
unfold scratchStart in *;lia.
Qed.

 



 
End Qayq.
