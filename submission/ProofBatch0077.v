From Candidate Require Import ProofBatch0047 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0006 ProofBatch0034 ProofBatch0070 ProofBatch0068 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0040 ProofBatch0011 ProofBatch0000 ProofBatch0055 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0028 ProofBatch0002 ProofBatch0063 ProofBatch0024 ProofBatch0003 ProofBatch0074 ProofBatch0039 ProofBatch0043 ProofBatch0001 ProofBatch0045 ProofBatch0014 ProofBatch0046 ProofBatch0073 ProofBatch0023 ProofBatch0029 ProofBatch0018 ProofBatch0021 ProofBatch0022 ProofBatch0076 ProofBatch0061 ProofBatch0065 ProofBatch0056 ProofBatch0059 ProofBatch0032 ProofBatch0075 ProofBatch0036 ProofBatch0009 ProofBatch0042 ProofBatch0035 ProofBatch0026 ProofBatch0025 ProofBatch0010 ProofBatch0004 ProofBatch0005 ProofBatch0020 ProofBatch0052 ProofBatch0049 ProofBatch0038 ProofBatch0037 ProofBatch0050 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0041 ProofBatch0071 ProofBatch0058 ProofBatch0062 ProofBatch0072 ProofBatch0019 ProofBatch0064 ProofBatch0066 ProofBatch0060.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Stdlib Require ZArith.
Module QXL.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QVJ QatG QwL QatB QBD Qm0 QWi Qfp Qdi QzZ QgM Q6Y Qdn QdB.
Lemma Yeos {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len:
(forall p n,YTz s hp tab size stride parts p n ->w2n p+n<=w2n b) ->Ynv s hp tab size stride parts(fun _ p=>records p) ->Ynv s hp tab size stride(Yeao parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdI s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->YvO parts tab stride ks ns ord cap ->YvO(Yeao parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(High:w2n ord+(cap+1)*8<=w2n b).
{ apply Ceiling;exists ks,ns,ord,pos,cap;split;[exact Layout|split;[exact End|split;[exact Min|split;[exact Installed|split;[exact Apart|right;right;right;auto]]]]]. }
destruct Layout as((Lo&Nodes&Order) &Keys&Rel&_);unfold YnJ;repeat split;right;lia. }
destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Nx&Twice&Min&Ak&An&Ao&End).
split.
+exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.
Theorem Yeot {F}(s:state 64 F)hp tab parts records zones fence bytes:YcM s hp tab parts records zones ->
(forall p n,Yen s hp tab parts records zones p n ->w2n p+n<=w2n fence) ->
(forall ad k p n,records ad ->zones ad k p n ->w2n p+n<=w2n fence) ->88<=w2n fence ->24<=bytes ->w2n fence+bytes<=w2n hp ->let more:=Yeao parts fence bytes in
YcM s hp tab more records zones/\Ycx more records zones fence bytes.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)Reads Zones Lo Wide End more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(Yeos s hp tab 20 24 parts records fence bytes(fun p n P=>Reads p n(or_introl P))Index)|].
refine(YeAr s s hp hp parts more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists fence,bytes;split;[right;auto|lia]|split].
+intros ad I;left;exact(Reads ad 40(or_intror(or_introl(conj I eq_refl)))).
+intros ad k p n I Z;left;exact(Zones ad k p n I Z).
Qed.
End QXL.
Module QIk.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QXL Qby QtL QeJ Qdi Qfh Qep Qa9 Qq7 Qayt QWi QVJ.
Lemma Yeou parts records zones p n q size:Ycx parts records zones p n ->w2n p<=w2n q ->w2n q+size<=w2n p+n ->Ycx parts records zones q size.
Proof.
intros((b&cap&Known&Lower&Upper) &Recs&Lists)L U.
split;[exists b,cap;split;[exact Known|lia]|split].
- intros ad I;destruct(Recs ad I);unfold YV in*;lia.
- intros ad k base len I R;destruct(Lists ad k base len I R);unfold YV in*;lia.
Qed.
Lemma Ypx {F}(s:state 64 F)hp r b n:Ybd s hp r ->YZ r b n ->w2n(Yx r)<=w2n b.
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_).
destruct Layout as((Lo&Nodes&Ord) &Keys&Rel&_);intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma YGN {F}(s:state 64 F)msg warm:List.Forall2(YaR s msg)message_access_rows warm ->w2n msg+176<=w2n(Yaa(memory s)msg 152) ->w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->forall r,List.In r warm ->w2n msg+176<=w2n(Yx r).
Proof.
intros W A B;inversion W as[|a r aa rs R Tail];subst.
inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yj s msg 152=Word(Yx r))in R;change(Yj s msg 160=Word(Yx q))in Q.
unfold Yaa in A,B;unfold Yj in R,Q;rewrite R in A,B;rewrite Q in B;cbn in A,B.
intros x[<-|[<-|[]]];lia.
Qed.
Theorem Yeov {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:Y7 s bs tx msg fence first owns ->Yo s hp ->Ycx parts records zones fence(w2n hp-w2n fence) ->w2n msg+176<=w2n(Yaa(memory s)msg 152) ->w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->YAN s hp parts records zones msg.
Proof.
intros(h&os&fs&ws&H&Al&High&Bs&Tx&Low&M&End&Bg&Tg&Rows&Tr&Warm&Gr&_)Ptr Slab A B.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
split;[apply(Yeou _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(Yeou _ _ _ _ _ _ _ Slab).
- pose proof(YGN s msg ws Warm A B r I);pose proof(Ypx s hp r p n Ready Seg);lia.
- destruct Ready as(Base&Width&Wide&Live);pose proof(Ycw s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
End QIk.
Module QfG.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qas Qby Qys QaR QIk Qm0 QbP QbA Qa9 Qaq QaA QaI QaP Qb9 Qdi Qad QU QbQ Qbq QaH.
Open Scope N_scope.
Definition YbA {F}(s:state 64 F)msg:Prop:=forall hp index,Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s hp index ->forall b len,YZ index b len ->YV b len msg 176/\forall warm r p k,List.Forall2(YaR s msg)message_access_rows warm ->List.In r warm ->Ybd s hp r ->YZ r p k ->YV b len p k.
Theorem Yeow {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns:YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Y7 s bs tx msg fence first owns ->w2n msg+176<=w2n(Yaa(memory s)msg 152) ->w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->YbA s msg.
Proof.
intros(h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)
(_&_&_&_&_&_&_&_&_&Fence&_)A B hp index Ptr Nm Ri b len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(YGN s msg warm Warm A B r In).
pose proof(Ypx s _ r p k R Piece);lia.
Qed.
End QfG.
Module Qb36.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qas Qby Qys QaR QIk Qm0 QbP QbA Qa9 Qaq QaA QaI QaP Qb9 Qdi Qad QU QbQ Qbq QaH.
Open Scope N_scope.
Import QfG QOk Qcj Qas Qb9.
Lemma Yeox {F}(s:state 64 F)msg hp h warm other r:List.Forall2(YaR s msg)message_access_rows warm ->List.Forall2(YaR s msg)message_access_rows other ->
(forall q,List.In q warm ->Ybd s hp q) ->List.In r other ->Ybd s h r ->List.In r warm.
Proof.
intros B T R I Live;pose proof(in_map Yx other r I)as Item.
rewrite<-(Ye9T s msg _ _ T),(Ye9T s msg _ _ B)in Item.
apply in_map_iff in Item as(q&Eq&J).
assert(q=r)by(exact(Ya8 s hp h q r(R q J)Live Eq));now subst.
Qed.
Theorem Yeoy {F}(s:state 64 F)msg hp index warm:FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s hp index ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybd s hp r) ->
(forall b k,YZ index b k ->YV b k msg 176/\
forall r p n,List.In r warm ->YZ r p n ->YV b k p n) ->YbA s msg.
Proof.
intros Name Ready Warm R Apart h ix H N I b k Seg.
assert(ix=index)by(apply(Ya8 s h hp ix index(YaQ s h ix I)(YaQ s hp index Ready));rewrite Name in N;now injection N).
subst ix;destruct(Apart b k Seg)as(M&W);split;[exact M|].
intros rs r p n B In Live S;exact(W r p n(Yeox s msg hp h warm rs r Warm B R In Live)S).
Qed.
End Qb36.
Module Qb37.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qas Qby Qys QaR QIk Qm0 QbP QbA Qa9 Qaq QaA QaI QaP Qb9 Qdi Qad QU QbQ Qbq QaH.
Open Scope N_scope.
Import QfG QOk Qcj Qas Qb9 Qb36 Qa3 QaP Qbh Qb3.
Lemma Yeoz {F}(s:state 64 F)(hp:word 64)top r q b k:YaB s top q ->Yx q=Yx r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YZ q b k ->YZ r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
assert(L:exists pos,YdI s(Yx q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yau q)(table_stride q)(YcX(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Theorem Yep0 {F}(s t:state 64 F)msg hp top old index warm:YbA s msg ->Yo s hp ->w2n msg+176<=w2n hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx old)) ->YaB s hp old ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index)) ->YaB t top index ->Yx index=Yx old ->(index=old \/w2n hp<=w2n(array_keys(table_arrays_at index))) ->List.Forall2(YaR s msg)message_access_rows warm ->List.Forall2(YaR t msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybd s hp r) ->(forall r,List.In r warm ->Ybd t top r) ->YbA t msg.
Proof.
intros Before Ptr Limit Nm R Nt Rt Addr Origin Ws Wt Ready Now.
apply(Yeoy t msg top index warm Nt Rt Wt Now).
intros b k Seg;destruct(Yeoz t hp top old index b k Rt Addr Origin Seg)as[Old|New].
- destruct(Before hp old Ptr Nm R b k Old)as(M&Groups);split;[exact M|intros r p n I S;exact(Groups warm r p n Ws I(Ready r I)S)].
- split;[right;lia|intros r p n I S;right].
destruct(Ready r I)as(L&W&Wide&Live);destruct(Ycw s hp _ _ _ _ Live L Wide p n S);lia.
Qed.
End Qb37.
Module Qn1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbh QaR QeJ QfG Qb37 Qas Qaq Qbo Qae QbA Qa9 QtL Qdh Qep QdW Qjs QRu Ql7 Qab QZ QQ QG QU QaI Qbq QaH Qad Qa3 Qn0 QkS QbP QY Qb9 QaA QcK Qbs QaW Qdc Qbd QaQ QbQ QaP Qm0 Qd8.
Open Scope N_scope.
Theorem Yep1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top offset:offset<=168 ->offset<>152 ->offset<>160 ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbA s msg ->owns fence(w2n first-w2n fence) ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbA t msg.
Proof.
intros OffBound NotAA NotAK M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Is Region H Stop Al Span G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
destruct Tables as(h&os0&fs0&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YV b k msg 176 ->YB b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(Ycw s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YV;lia|exact C]]. }
assert(BoEq:old=os0).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact B].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact T].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaR t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaR s msg row item ->YaR t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:Yc1 t top owns((old++fresh)++ws0)).
{ apply(YkI s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
assert(Full:Y7 t bs tx msg fence first owns).
{ exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by(cbn;tauto);assumption. }
assert(Dt:YcM t top dir parts records zones).
{ eapply(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a C;destruct(Ynk s hp dir parts records zones Dir b k Piece)as(_&_&End).
destruct(proj1 Heat)as(Cover&Rows&Zones).
apply Keep;[destruct C;lia|refine(Away b k a _ C);exact(YCc s hp dir parts records zones msg 176(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rows Zones b k Piece)]. }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a S C;pose proof(Yde s hp index b k Ready S).
apply Keep;[destruct C;lia|exact(Away b k a(proj1(Is hp index H Name Ready b k S))C)]. }
assert(IName:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index)))by(rewrite G by(cbn;tauto);exact Name).
split;[|exact(Yep0 s t msg hp top index index ws0 Is H ltac:(lia)Name Ready IName Ix eq_refl(or_introl eq_refl)Warm Wt(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))) ].
assert(HeatT:YAN t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split;[exact Wt|]].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))|].
exact(Yeb7 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- eapply YkI;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Field&Slot)];[now left|right;exists i;split;[exact Field|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Before.
unfold YB;assert(i+8<=72)by(cbn in Field;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Packet HeatT).
Qed.
Theorem YGC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbA s msg ->owns fence(w2n first-w2n fence) ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbA t msg.
Proof.
apply(Yep1 s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top 48);lia.
Qed.
Lemma Yyd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->owns fence(w2n first-w2n fence) ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbA s msg ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbA t msg.
Proof.
intros M Mem G Dom Byte Owned(Scan&Ix).
pose proof(proj1 Scan)as(hp&old&fresh&warm&Ptr&Al&Max&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite G).
exact(YGC s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
M Scan Ix Owned Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)G)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qn1.
Module Qb38.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
Import Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QjF Qcf Qbp Qdq Qw1 Qlo.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeaT bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\Yo0 s bs bo arr).
End Stages.
End Qb38.
Module QZ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qane Qu7.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 Qd8 QmQ Qib Qbs QaW Qep QkB Qdh Qev Qcm QnF Qk4 Qaq QeS Qae QaH Qan Qa3 QaP Qk2 Qbd Qd7 QaD Qf0 QY QZ Qa6 Qbv QZF Qavf Qr7.
Theorem Yep2 {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx:system_builder_geometry en bs tx arr buf floor ->YFw en bo arr oldidx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->Yof t bo(w2n arr+128)[(56,arr);(64,idx)] ->YeCQ t pl rows n bs ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->YbR t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor]
(h&key&l&owner&old&H&K&L&Cap&Low&Before&End&Gap&Out&Read)Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as<-;rewrite J in L;injection L as<-.
destruct Read as(B&_&Sponge&_&_&Apart&_);rewrite Bs in B;injection B as<-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YeHI t bs pl rows n bo arr tx log buf cell directory floor Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp&os&fs&Hp&_).
destruct(YeHG t bs pl rows n bo arr tx log buf hp Group Hp Sponge Apart)as(tab&R).
exists idx,hp,(YE bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End QZ3.
Module Qb39.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qane Qu7.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 Qd8 QmQ Qib Qbs QaW Qep QkB Qdh Qev Qcm QnF Qk4 Qaq QeS Qae QaH Qan Qa3 QaP Qk2 Qbd Qd7 QaD Qf0 QY QZ Qa6 Qbv QZF Qavf Qr7 QZ3 QeE Qa7 Qb7 Qag.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Definition Yep3 k:=if bool_decide(k=strlit "bal_key_buf")then Yhr else Ydm.
Example system_catalog_key_checks:forallb(fun k=>forallb(Qag.entry_ok k(Yep3 k))(functions guestAst) &&keeps_key k(Yep3 k)body)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yep4 {F}(en t:state 64 F)rv:code en=Yh ->evaluate(body,en)=(Some(panSem.Return rv),t) ->forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k.
Proof.
intros C Run k In;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k In)as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yar _ _ Closed(body,en)C Good _ _ Run).
Qed.
End Qb39.
Module QiI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qane Qu7.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 Qd8 QmQ Qib Qbs QaW Qep QkB Qdh Qev Qcm QnF Qk4 Qaq QeS QaH Qan Qa3 QaP Qk2 Qbd Qd7 QaD Qf0 QY QZ Qa6 Qbv QZF Qavf Qr7 Qsh Qgo Qa7 QJ Qac QbN QaS Qae Qbf.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QfJ QaR QaA QbF Qlo QgF QaI QPm Qys QiG Qm0 Q21 Qon QwI Qb39 Qbr QiB.
Lemma Yep5 {F}(s:state 64 F)bs tx msg fence first bo arr owns:Y7 s bs tx msg fence first owns ->owns bo(Yc6 bo arr) ->Yo0 s bs bo arr.
Proof.
intros(h&old&fresh&warm&H&A&Max&BL&TL&Fence&MH&End&Bs&Ts&Bind&Tr&W&Group&_)Own.
assert(Member:forall r,List.In r old ->List.In r((old++fresh)++warm))by(intros r I;apply in_or_app;left;apply in_or_app;now left).
intros hp xs B Ready.
assert(E:xs=old)by(exact(Yvz s hp h bs _ xs old B Bind(fun r I=>YaQ s hp r(Ready r I)) (fun r I=>proj1(proj1 Group r(Member r I))))).
subst xs;intros r I b len S;exact(proj2(proj1 Group r(Member r I))bo _ b len Own S).
Qed.
Lemma YdY {F}(s:state 64 F)bs tx msg fence first(owns small:word 64->N->Prop):
(forall b len,small b len ->owns b len) ->Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Sub b len S)))].
intros r I;destruct(proj1 Gr r I)as(R&Away);split;[exact R|].
intros b len d size S Reg;exact(Away b len d size(Sub b len S)Reg).
Qed.
Lemma Yep6 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp:Yo s hp ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n hp).
Proof.
intros H(top&parts&records&zones&old&fresh&index&T&D&B&Tr&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Fl&Bound&Regions&_).
unfold Yo in H,T;rewrite H in T;injection T as<-.
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeFY s hp dir parts records zones _ D(N.le_refl _)).
Qed.
Definition Yep7:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"].
Example wrapper_key_checks:forallb(fun k=>keeps_key k(Yep3 k)Ybf)Yep7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yep8 {F}(s t:state 64 F)packet bs pl rows n bo arr tx log buf ws dir floor msg fence first stop owns:mapped s ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->YkJ bo arr pl rows n bs(fun c=>c=ws)s ->system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns bo(Yc6 bo arr) ->Y7 t bs tx msg fence first(Yah owns packet stop) ->Ymf t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) ->
(forall a,YgR pl bo a ->memory t a=memory s a) ->YkJ bo arr pl rows n bs(fun c=>c=ws)t/\Yo0 t bs bo arr.
Proof.
intros M Run(Out&All)Geo Sk J Cover Gap Tables Scan Keep.
pose proof(All ws eq_refl)as(Payload& (idx&Journal) &_).
pose proof(proj1 Payload)as Bs.
pose proof Tables as(hp&old&fresh&warm&H&A&Max&BsEnd&TxEnd&Fence&Msg&Top&Bt&_).
assert(Names:forall k,List.In k Yep7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k I)as C.
apply Bool.andb_true_iff in C as(Closed&_).
exact(Yar _ _ Closed(Ybf,s) (proj1 M)
((proj1(forallb_forall _ _))wrapper_key_checks k I)_ _ Run). }
assert(Pay:YeCQ t pl rows n bs).
{ destruct Payload as(_&P&PE&R&RE&Row&Count);split;[exact Bt|].
repeat split;try assumption;unfold Yj;rewrite Keep by(unfold YgR;cbn[List.In];tauto);assumption. }
assert(Fields:Yof t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Journal as(h&key&j&owner&tab&_&_&_&_&_&_&_&_& (Bo&Bound&_&Fields) &_).
split;[rewrite(Yar _ _(proj1 block_output_name_checked) (Ybf,s)(proj1 M)eq_refl _ _ Run);exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact H|pose proof Geo as[_ _ _ Base _ High _];lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&Dom&Read);split;[exact Fit|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite Keep;[exact Read|]. unfold YgR;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto. }
pose proof(Yqh t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdY t bs tx msg fence first _ _(fun b len P=>match P with or_introl x=>or_introl(Cover b len x)|or_intror x=>or_intror x end)Tables))as Gr.
pose proof(YeHx s t bs pl rows n bo arr tx log buf ws dir floor idx idx(w2n hp)msg fence first
Geo Journal Sk Bs J Names Fields Pay Gr(Yep6 t bs pl rows n bo arr tx log buf ws dir floor packet _ hp H Scan))as Cat.
split;[split;[|intros c ->;exact Cat]|exact(Yep5 t bs tx msg fence first bo arr _ Tables(or_introl Gap))].
apply(YQx t bo arr pl rows n bs ws _ Cat).
unfold Yj;rewrite Keep by(unfold YgR;cbn[List.In];tauto).
exact(Yefq s bo arr _ Out).
Qed.
End QiI.
Module Qb3A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QaA QtD QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qb32 QiG Qys QaR Qm0 Qae Q75 QiL Qb33 Qaa.
Theorem Yep9 {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,let more:=Yah owns packet stop in
let Inv:=fun u=>Y7 u bs tx msg fence first more/\
Ymf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in
reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\table_heap_frame s en packet stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en/\
(Inv mid ->Inv t/\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeFl s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(Y6P s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(Ygb mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr&Cat).
destruct(YeoW post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G&C&Words).
split;[exact(Ygb last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
intros a End;change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qb3A.
Module Qb3B.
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
Import Qbr QC0 QuT QmJ QiV QdJ QmT QrL QA9 QYi QiT Qfn QaX QaN QaB Qfv Qam Qbf Qae Qbo QbP QjF QaV QaK QcJ QPV QY QQw QU Qab QZ Qau Qad QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb33 QiL QaR QiG Qc0 QtD QbF.
Theorem YepA {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route last stop,reached Ybf s YdG route/\evaluate(YdG,route)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya route(strlit "msg")msg/\Yj route msg 24=Word ptr/\
Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
table_heap_frame s route packet stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\Y7 route bs tx msg fence first(Yah owns packet stop) /\
Ymf route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(YgK _ _ _ _(proj1 Yq1)_ _ _ _ _(reached_root Ybf s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y41 _ _ _ _ _ Path)as Steps;change(follows_route YoK Yho s YdG route)in Steps.
destruct(YPY s route YdG msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQD(strlit "out")YdG ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(YjU _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YAW s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YK8 s route YdG packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(Yz9 key(Reflected key In)s route YdG packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbD _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
exact(Y6P s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End Qb3B.
Module Qic.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG Qaf Qaa Qac QU Qbr QeD Qw1 Qb38 QiI Qb3A QaA QaR Qc0 QbF QdJ QiV Qar Qr7 QtD QiG Qys QfJ Qcq Qbs Qf0 Qcm QaP Qbo Qae QJ Qaz QaD QY Qlo QiB Qsh QaK Qca QgF QZ Qbv QaV Qaj Qa4 QQ Qab Qam Qad Qdq Qb3B QiL Qaq QbP.
Open Scope N_scope.
Definition Yiy pl bo a:=YgR pl bo a \/YB bo 72 a.
Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).
Definition YepB(s:state 64 F)msg ptr tx log buf dir floor fence first:=Ya s(strlit "msg")msg/\YpF s msg/\Yj s msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
system_builder_geometry s bs tx arr buf floor/\
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
YaT s bs tx msg fence first(regions tx log buf fence first) /\
Ygd s bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Definition wrapper_packet_origin p(en:state 64 F)msg packet:=exists site ls ret,let entry:=set_locals ls(dec_clock site)in
reached QG.entry_call start YcP site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord packet)),ret) /\lower<=clock ret/\
Ya entry(strlit "msg")msg/\Yo entry packet/\reached Ybf entry p en.
Definition YepC(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin Ycj en msg packet ->reached QG.entry_call start Ycj en ->evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Definition YepD(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin YdG route msg packet ->reached QG.entry_call start YdG route ->evaluate(YdG,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybf entry YdG route ->registered route ->registered last/\forall a,watch a ->memory last a=memory route a.
Theorem YepE(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):let s:=set_locals ls(dec_clock site)in
mapped start ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yo s packet ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->YepC s msg tx log buf dir floor fence first owns watch) ->YepD s msg tx log buf dir floor fence first owns watch ->exists stop,Y7 ret bs tx msg fence first(Yah owns packet stop) /\
Ymf ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process Create.
assert(Visit:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybf s p en ->wrapper_packet_origin p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(YepA s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Layout&Keys&Init).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)End ltac:(lia)Msg Target Out Room Span Before Layout Keys To Init)as(Last&Keep).
destruct(Ygb last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr&Scan).
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yl ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(Yep9 s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)as(en&mid&frame&stop&To&Body&Msg&Room&Span&Layout&Keys&Init&Finish).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End&Keep).
destruct(Finish End)as((Returned&Scan) &Tail).
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.
End Wrapper.
End Qic.
Module Qb3C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYO Qbg QZ QaF Qac Qaa Qad QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Import Qn1 QeJ QfG QaR Qae QcR Qic QfJ Qaq.
End Qb3C.
Module QOv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Theorem YZR {F} root(start:state 64 F) (P:state 64 F->Prop)leaf allow p:mapped start ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->Yd0 root start P q) ->
(forall site f args,allow f=true ->YN site f args ->YcF root start P site f args) ->YeN leaf allow p=true ->Yd0 root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun s:state 64 F=>exists u,mapped u/\P u/\Yy s=Yy u/\memaddrs s=memaddrs u/\be s=be u).
assert(Get:forall s,Live s ->P s)by(intros s(u&Mu&Pu&E&D&B);exact(Move u s Mu E D B Pu)).
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:Yd0 root start Live p).
{ refine(YdDZ root start Live _ leaf _ allow _ M p Check).
- intros x y E D B(u&Mu&Pu&H&A&O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros q Ok x r y At L Run Flow;apply(Pack y(YQ _ _ _ _ Run(path_mapped _ _ _ _ M At))).
exact(Leaves q Ok x r y At(Get x L)Run Flow).
- intros site f args Ok Here x body ls rt r y At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack y(YQ _ _ _ _ Run(Mx:mapped(set_locals ls(dec_clock x))))).
exact(Calls site f args Ok Here x body ls rt r y At(Get x L)Enter Run Flow). }
intros x r y At Px Run Flow;apply Get;exact(Plan x r y At(Pack x(path_mapped _ _ _ _ M At)Px)Run Flow).
Qed.
End QOv.
Module Qb3D.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw Qa0b QwB QaWI Ql3 QaO.
Definition YepF(a1 a2:exp 64):prog 64:=panLang.Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")[a1;a2].
Definition YepG g1 rest1 g2 er ea:prog 64:=If g1(Seq(YepF(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))rest1)
(If g2(YepF(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea)).
Example after_tx_alloc_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 e2 sh3 e3 g1 rest1 g2 er ea st3a st3b eg ega,YPl=Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1(Dec(strlit "t")sh2 e2(Dec(strlit "nfields")sh3 e3(Seq(YepG g1 rest1 g2 er ea)
(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbD1))))))))
/\QaO.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "top")rest1=true/\arena_check decoder_arenas(panLang.Call mr(strlit "memzero")ma)=true/\arena_check decoder_arenas(YepG g1 rest1 g2 er ea)=true/\call_global_check heap_key(enabled YbCy)(panLang.Call mr(strlit "memzero")ma)=true/\call_global_check heap_key(enabled YbCy)(YepG g1 rest1 g2 er ea)=true.
Proof. do 21 eexists;split;[reflexivity|vm_compute;repeat split]. Qed.
Example rlp_decoder_shape:exists er ea sh e,YyW=Seq(If(Cmp asm.Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))(Raise er ea)panLang.Skip)(Dec(strlit "b0")sh e YbD0).
Proof. do 4 eexists;reflexivity. Qed.
Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_dec {F}mk target(u:state 64 F)k sh e b s:caller_path mk target u(Dec k sh e b)s ->mk(Dec k sh e b)=false ->exists v,eval s e=Some v/\caller_path mk target u b(set_var k v s).
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma YSE {F}mk target(u s:state 64 F):caller_path mk target u target s ->mk target=true ->u=s.
Proof. intros P Mk;inversion P;subst;congruence. Qed.
Lemma YepH {F}(s t:state 64 F)a1 a2 st rm:mapped s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->evaluate(YepF a1 a2,s)=(None,t) ->exists v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAq st rm v.
Proof.
intros M E1 E2 E;destruct(Ydio _ _ _ _ _ E)as(b&ls&rt&v&z& (vs&A&L&_) &Run& ->).
cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as<-.
rewrite(proj1 M)in L.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YaAs st rm b ls rt(dec_clock s)z v M L Run)].
Qed.
Lemma YepI {F}(s t:state 64 F)src n g1 rest1 g2 er ea:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->QaO.framed(strlit "top")rest1=true ->evaluate(YepG g1 rest1 g2 er ea,s)=(None,t) ->exists st rm v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAq st rm v/\
((st=src+n2w 1/\rm=n-n2w 1)%w \/(st=src/\rm=n)).
Proof.
intros M Ps Ls Fr E;unfold YepG in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g1)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya3 _ _ _ _ E)as(u&C&R).
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
destruct(YepH s u _ _ _ _ M E1 E2 C)as(v&Tv&Fv).
exists(src+n2w 1)%w,(n-n2w 1)%w,v;split;[rewrite(QaO.Ybi _ rest1 Fr _ _ _ R Logic.I);exact Tv|split;[exact Fv|left;split;reflexivity]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g2)as[[[w2]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w2=n2w 0))).
+destruct(YepH s t(Var Local(strlit "p"))(Var Local(strlit "len"))src n M Ps Ls E)as(v&Tv&Fv).
exists src,n,v;split;[exact Tv|split;[exact Fv|right;split;reflexivity]].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s ea);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Example tx_alloc_keys:prefix_target(Yfd "tx")[strlit "p";strlit "len"]YyW=Some(DecCall(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YPl).
Proof. reflexivity. Qed.
Example tx_alloc_heap:call_global_check heap_key(enabled YbCy)(before_mark(Yfd "tx")YyW)=true.
Proof. vm_compute;reflexivity. Qed.
Example slices_marked:Yfd "lst" YbD1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yh(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YepJ {F}(s:state 64 F)arr c lo hi lo' hi':YsT s arr c lo hi ->lo'<=lo ->hi<=hi' ->YsT s arr c lo' hi'.
Proof. intros D L H j J;destruct(D j J)as(p&m&Dd&A&B&C);exists p,m;split;[exact Dd|lia]. Qed.
Lemma guard_skip {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.
 
End Qb3D.
Module Qb3E.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QdJ Qa1C Qik Qcf QQJ Qa5n Qdd Qfv QaO.
Import alignment.
Import list.
Import QaXR QoZ QbB Qdd Qb3D.
Local Opaque evaluate.
Definition narrow(x:varname):bool:=existsb(fun n=>bool_decide(n=x))[strlit "v";strlit "w";strlit "data"].
Definition small(x:varname)(sh:shape):bool:=negb(narrow x) || (panProps.is_wf_shape_nil sh&& (size_of_shape sh<=? 24)).
Lemma YepK:forallb(YcLx small)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YepL {F} name sh e p(s t:state 64 F):evaluate(Dec name sh e p,s)=(None,t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(None,u) /\t=YcQ s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:B;[|discriminate]. apply bool_decide_spec in B. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists v,u;auto.
Qed.
Lemma YepM {F} name sh f es p(s t:state 64 F):evaluate(DecCall name sh f es p,s)=(None,t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\
evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\t=YcQ s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Ok;[|discriminate]. apply andb_true_iff in Ok as(O1&_);apply bool_decide_spec in O1.
destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption||reflexivity.
Qed.
Lemma YepN(ws:list(word_lab 64))addr m m':mem_stores addr ws ordinaryDomain m=Some m' ->forall a,w2n addr+8*list.LENGTH ws<=w2n a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m E a Above;cbn[mem_stores]in E.
- injection E as<-;reflexivity.
- unfold mem_store in E;destruct(classical_dec(pred_set.IN addr ordinaryDomain))as[inside|];[|discriminate].
destruct(YCp _ inside)as[_ room];change(w2n addr+8<=33806089704)in room.
cbn[list.LENGTH]in Above.
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8).
{ unfold word_add;rewrite w2n_n2w;change(w2n(byte.bytes_in_word:word 64))with 8;rewrite N.mod_small;[lia|change(w2n addr+8<18446744073709551616);lia]. }
rewrite(IH _ _ E a ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Lemma YepO {F}(s t:state 64 F)e value addr v:mapped s ->eval s e=Some(ValWord addr) ->eval s value=Some v ->evaluate(Store e value,s)=(None,t) ->globals t=globals s/\forall a,w2n addr+8*list.LENGTH(flatten v)<=w2n a ->memory t a=memory s a.
Proof.
intros M A V E;split;[exact(proj2(Ybl _ _ _ _ E))|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E.
cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection E as<-|discriminate];exact(YepN _ _ _ _ W).
Qed.
Lemma Y0F {F}(s t:state 64 F)e value:evaluate(Store e value,s)=(None,t) ->exists v,eval s value=Some v.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[a]| |]|];try discriminate E;destruct(eval s value)as[v|];[eauto|discriminate E].
Qed.
Definition YepP {F}(pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->Ysd small s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s tx_key tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaK t hp fp sp/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Lemma YepQ {F} p:YlJ no_reads p=true ->@YepP F p.
Proof.
intros Q s t tx hp fp sp M W P O T Room E;pose proof(Yf7 _(@Yhb F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaK;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma YepR{A}(l m:list A):list.LENGTH(l++m)=list.LENGTH l+list.LENGTH m.
Proof. induction l as[|x l IH];cbn[list.LENGTH app];[reflexivity|rewrite IH;lia]. Qed.
Lemma YepS(vs:list(panSem.v 64))(x:panSem.v 64):In x vs ->list.LENGTH(flatten x)<=list.LENGTH(flatten(RStruct vs)).
Proof.
induction vs as[|y vs IH];intros I;[destruct I|];cbn[flatten list.MAP]in*;cbn[List.concat];rewrite YepR.
destruct I as[<-|I];[lia|specialize(IH I);lia].
Qed.
Lemma YepT {F}(s:state 64 F)x(v:panSem.v 64):Ysd small s ->narrow x=true ->FLOOKUP(locals s)x=Some v ->list.LENGTH(flatten v)<=24.
Proof.
intros W N X;pose proof(W x v X)as Sm;unfold small in Sm;rewrite N in Sm;cbn[negb orb]in Sm.
apply andb_true_iff in Sm as(Wf&Sz);apply N.leb_le in Sz;rewrite(length_flatten_eq_size_of_shape v Wf);exact Sz.
Qed.
Lemma YepU {F} off x:off+192<=400 ->narrow x=true ->
@YepP F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(Var Local x)).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y0F _ _ _ _ E)as(v&X);change(FLOOKUP(locals s)x=Some v)in X.
destruct(YepO s t _(Var Local x)(tx+n2w off)%w v M(Ybe _ _ _ _ T)X E)as(G&Keep).
pose proof(YepT s x v W Nx X)as Len.
split;[unfold YaK;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YepV {F} off x i:off+192<=400 ->narrow x=true ->
@YepP F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(RField i(Var Local x))).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y0F _ _ _ _ E)as(c&V).
pose proof V as V';cbn[eval]in V';destruct(FLOOKUP(locals s)x)as[d|]eqn:X;[|discriminate V'].
destruct d as[w0|vs|nm fl];try discriminate V'.
destruct(i<?list.LENGTH vs)eqn:Li in V';[injection V' as<-|discriminate V'].
apply N.ltb_lt in Li.
pose proof(YepT s x _ W Nx X)as Len.
assert(LL:N.of_nat(length vs)=list.LENGTH vs)by(clear;induction vs as[|y vs IH];cbn[length list.LENGTH];[reflexivity|rewrite<-IH;lia]).
assert(Ln:(N.to_nat i<length vs)%nat)by lia.
assert(Cl:list.LENGTH(flatten(EL i vs))<=24).
{ rewrite EL_nth by exact Li;pose proof(YepS vs _(nth_In vs ARB Ln))as Q;lia. }
destruct(YepO s t _ _(tx+n2w off)%w _ M(Ybe _ _ _ _ T)V E)as(G&Keep).
split;[unfold YaK;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YepW {F} p q:QaO.framed tx_key p=true ->decls_good small p=true ->
@YepP F p ->@YepP F q ->@YepP F(Seq p q).
Proof.
intros K D L R s t tx hp fp sp M W P O T Room E;destruct(Ya3 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M W P O T Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(QaO.Ybi _ _ K _ _ _ Part Logic.I);exact T).
pose proof(YcM5 small YepK(p,s)(proj1 M)D W _ _ Part)as Wu.
destruct(R _ _ _ _ _ _(YQ _ _ _ _ Part M)Wu Pu O Tu Room End)as(Pt&Ct).
split;[exact Pt|intros a L1 L2;rewrite(Ct a L1 L2);apply Cu;assumption].
Qed.
Lemma YepX {F} e p q:@YepP F p ->@YepP F q ->@YepP F(If e p q).
Proof.
intros L R s t tx hp fp sp M W P O T Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M W P O T Room E)|apply(R _ _ _ _ _ _ M W P O T Room E)].
Qed.
Lemma field_decl {F} key sh e p:key<>tx_key ->small key sh=true ->@YepP F p ->@YepP F(Dec key sh e p).
Proof.
intros Ne Sk IH s t tx hp fp sp M W P O T Room E;destruct(YepL _ _ _ _ _ _ E)as(v&u&_&Sh&Run& ->).
assert(Wv:Ysd small(set_var key v s))by(apply(YcM0 small _ key v W);rewrite<-Sh;exact Sk).
apply(IH(set_var key v s)u tx hp fp sp M Wv P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact Room|exact Run].
Qed.
Lemma YepY {F} key f args:@frame_call F f ->@YepP F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M W P O T Room E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a L1 L2;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Lemma YepZ {F} key shape f args q:key<>tx_key ->small key shape=true ->@frame_call F f ->@YepP F q ->
@YepP F(DecCall key shape f args q).
Proof.
intros Ne Sk Callee IH s t tx hp fp sp M W P O T Room E.
destruct(YepM _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Sh&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Wb:Ysd small bound)by(apply(YcM0 small _ key val W);rewrite Sh;exact Sk).
destruct(IH bound last tx hp fp sp Mm Wb Q O Tb Room Body)as(Pt&Clean).
split;[exact Pt|intros a L1 L2;change(memory last a=memory s a);rewrite(Clean a L1 L2);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Theorem Yepa {F}:@YepP F(before_mark YbCB YJo).
Proof.
cbv[YJo YbD1 YPl YbCz YbD0 prefix_target Yfd YbCB YyW Yi guestFn_decode_transaction_rlp body before_mark].
repeat first[apply YepQ;reflexivity|apply YepU;[vm_compute;congruence|reflexivity]|apply YepV;[vm_compute;congruence|reflexivity]|apply YepW;[reflexivity|vm_compute;reflexivity| |]|apply YepX|apply field_decl;[discriminate|vm_compute;reflexivity|]|apply YepY;first[exact(@Ycrc F)|exact(@Ycrb F)|exact(@YbBQ F)|exact(@Ycrd F)]|apply YepZ;[discriminate|vm_compute;reflexivity|exact(@Ycre F)|]].
Qed.
End Qb3E.
Module Qb3F.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qt4 QN QT QJ Qaf QQ Qam Qab Qaa Qac Qaw Qbn QaU QdT Qb0I QaP Qao Qad Qae Qjn QbP Q2B QdI Qa0 Qag QU QZ QaN Qaj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yepb {F}(s t:state 64 F)r:mapped s ->evaluate(Yy8,s)=(r,t) ->YaX r ->exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "daddr")val(set_locals(locals s)z)in
child_run Yy8 s YbeQ mid/\
evaluate(YbeQ,mid)=(r,last) /\Yl t=Yl last.
Proof.
intros M E Flow;unfold Yy8 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(YbeQ,_))as[o last]eqn:Rest in E;injection E as<- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply continuation_run;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as<- <-;destruct(YcD s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.
Lemma Yepc {F}(s t:state 64 F)r:mapped s ->evaluate(YbeQ,s)=(r,t) ->YaX r ->exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")YbeN b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yl mid=Yl z/\
evaluate(YbeO,s)=(None,mid) /\evaluate(Ykt,mid)=(r,t).
Proof.
intros M E Flow;unfold YbeQ in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YbeO,s))as[o mid]eqn:C in E.
assert(Out:YaX o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
pose proof C as Run;unfold YbeO in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")YbeN b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];injection Run as<- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as<- <-;destruct(YcD s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Import Qaby Qbb.
Theorem Yepd {F}(s t:state 64 F)hp r:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yy8,s)=(r,t) ->YaX r ->exists mid last,reached Yy8 s Ykt mid/\Ya mid(strlit "daddr")hp/\
evaluate(Ykt,mid)=(r,last) /\Yl t=Yl last/\
Yo mid(Yab hp(n2w 24)) /\w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yz/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s/\be mid=be s/\YdH s mid(w2n hp)20.
Proof.
intros M H Max Eval Flow.
destruct(Yepb s t r M Eval Flow)as(b&ls&rt&val&z&last&En&Alloc&Edge&Tail&End).
destruct(Y9l s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
set(entry:=set_var(strlit "daddr")(ValWord hp)(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Me.
destruct(Yepc entry last r Me Tail Flow)as(p&loc&sh&v&fin&mid&Call&Copy&Fr&Copied&Rest).
assert(Fn:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Call as(vs&A&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
pose proof(YNT(set_locals loc(dec_clock entry))fin _(proj1 Me)Copy)as G.
assert(Gl:globals mid=globals z)by(exact(eq_trans(f_equal(@globals _ _)Fr)G)).
pose proof(evaluate_invariants _ _ _ _ Copy)as(D&_&B&_).
assert(Reached:reached Yy8 s Ykt mid)by(eapply reached_child;[exact Path|exact(seq_right_run _ _ _ _ Copied)]).
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Dst:Ya entry(strlit "daddr")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Named:Ya mid(strlit "daddr")hp)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Copied));exact Dst).
exists mid,last;split;[exact Reached|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yo;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[exact(eq_trans(f_equal(@memaddrs _ _)Fr)(eq_trans D Dom))|split;[exact(eq_trans(f_equal(@be _ _)Fr)(eq_trans B Byte))|]]].
destruct(Yd8O entry mid hp Me Dst ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copied)as(_&_&Around).
intros a Away;rewrite(Around a Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qb3F.
Module Qb3G.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu QDU Qah QJ Qaf Qao QN QT Qds Qir QQ QG Qaa Qac Qab QQw.
Fixpoint site_invariant_check(leaf:prog 64->bool)(callee:prog 64->funname->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b|If _ a b=>site_invariant_check leaf callee a&&site_invariant_check leaf callee b|While _ b=>ordinary_with_bytes b&&site_invariant_check leaf callee b|Dec _ _ _ b=>site_invariant_check leaf callee b|DecCall _ _ f _ b=>callee p f&&site_invariant_check leaf callee b|Call(Some(dst,None))f _=>local_destination dst&&callee p f|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yy t=Yy s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Hypothesis leaves:forall p,leaf p=true ->Yd0 root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YN p f args ->YcF root start P p f args.
Theorem Yepe p:site_invariant_check leaf callee p=true ->Yd0 root start P p.
Proof.
induction p;cbn[site_invariant_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YbMe;[exact same|auto].
- rewrite andb_true_iff;intros(A&B);apply YbMc;auto.
- rewrite andb_true_iff;intros(A&B);apply YbMd;auto.
- rewrite andb_true_iff;intros(K&B);apply YbMj;[exact same|exact K|auto].
- lazymatch goal with|-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L&K);apply YbMg;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q);apply YbMf;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.
Theorem Yepf {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow p:mapped start ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->Yd0 root start P q) ->
(forall site f args,allow site f=true ->YN site f args ->YcF root start P site f args) ->site_invariant_check leaf allow p=true ->Yd0 root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun x:state 64 F=>exists u,mapped u/\P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Live x ->Live y).
{ intros x y G(u&Mu&Pu&Du&Bu&Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At(u&Mu&Pu&Du&Bu&Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:Yd0 root start Live p).
{ refine(Yepe root start Live Same _ _ _ _ p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YQ _ _ _ _ E Mx)).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Leaves q Leaf x r t At(Get q x At Prior)E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Calls q f args Test Here x b ls rt r t At(Get q x At Prior)Enter E Flow). }
intros x r t At Px E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Run x r t At(Pack x Mx(reached_byte_order _ _ _ _ At)Px)E Flow)as(u&Mu&Pu&Du&Bu&G).
apply(Move u t Mu G);[rewrite Du,(proj2 M),(proj2(YQ _ _ _ _ E Mx));reflexivity|rewrite Bu;exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At))|exact Pu].
Qed.
End Qb3G.
Module Qyd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qgg QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qfb QaU Qbn Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YkA field:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")(Ym8 field).
Definition Yepg field(q:prog 64):bool:=match q with|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "htab_set") &&YcNa field args|_=>false end.
Definition Yeph q:=existsb(fun field=>Yepg field q)[Ysw;block_reads;transaction_code;warm_addresses].
Lemma Y9L q:Yeph q=true ->exists field,q=YkA field.
Proof.
intros Pass;apply existsb_exists in Pass as(field&_&P);exists field.
unfold Yepg in P;repeat match type of P with context[match ?v with _=>_ end]=>destruct v;try discriminate P end.
apply andb_true_iff in P as(Fn&Args);apply bool_decide_spec in Fn;apply YcNc in Args;subst;reflexivity.
Qed.
Lemma YQG {F} tab(s t:state 64 F)r:code s=Yh ->evaluate(YkA tab,s)=(r,t) ->YaX r ->exists p ls rt rv z,QJ.entry_call s(strlit "htab_set")(Ym8 tab)p ls rt/\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\t=set_locals(locals s)z.
Proof.
intros C E Flow.
assert(Norm:normal_or_return r).
{ destruct r as[[| | | |v|tag v|]|];try contradiction;try exact I.
change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjE(YkA tab,s)C ltac:(destruct tab;vm_compute;reflexivity)_ _ E v eq_refl). }
destruct(YbE _ _ _ _ _ E Norm)as(vs&p&ls&rt&rv&z&A&L&B& -> &End).
exists p,ls,rt,rv,z;split;[exists vs;split;[exact A|split;[exact L|exact(YkH _ _ _ _ E)]]|auto].
Qed.
End Qyd.
Module QzP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QY QZ.
Open Scope N_scope.
Definition YrP {F}(s:state 64 F)(msg bs:word 64):=exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\
Yj s msg 24=Word ptr/\Yj s msg 32=Word ptr.
Lemma Yepi {F}(s t:state 64 F)msg bs hp stop:YrP s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YrP t msg bs.
Proof.
intros(ptr&Lo&Hi&A&B)Frame Room;exists ptr;split;[exact Lo|split;[exact Hi|]].
unfold Yj in*;split;rewrite(table_older_words _ _ _ _ Frame);try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QzP.
Module Qb3H.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qfb QaU Qbn Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O Qaa QU Qam Qag ProtectedGlobal Qa2 Qbc.
Import Qbj Qkr QbB QC0 Qbr QcY QzP Qga QMr Qaad QAH Qxj QaA8 Qax QVq QaO Qbw QZ QaL QY QjM QFj QaF.
Definition YYz(q:prog 64):=match q with|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "recipient") &&
(bool_decide(name=strlit "is_account_alive") ||bool_decide(name=strlit "ext_code_of"))
|_=>false end.
Definition Yepj:=DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd43]
(Seq(If Yd49 Yd48 panLang.Skip)YGA).
Example recipient_reads_scoped:forallb(YaG YYz Yob)(functions guestAst)=true/\
scoped_slot(strlit "recipient")YYz Yob Yepj=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yepk {F}(en u:state 64 F)ev msg bs q f args:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->YrP en msg bs ->reached YaI en q u ->YN q f args ->YYz q=true ->exists ptr,Ya u(strlit "recipient")ptr/\sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs.
Proof.
intros C Ev D Link(ptr&Low&High&Target&Dest)Visit Here Mark.
rewrite dispatch_reads_message in Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- &_)|(p&t&First&Tail)];[contradiction|].
inversion First;subst;pose proof(YeI en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _|- _=>rewrite Read in E;injection E as<- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(Zero:forall w,eval s YLm=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal YZT(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZT)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIK s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yj en msg 24=Word v)in T;rewrite Target in T;injection T as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0055.QMr.Yd4A _ _ _ _ _ _ _ _ Zero Here Tail)as(R1&_).
destruct(Ya2 _ _ _ _ R1)as[(<- &_)|(b&cur&Bind&R2)];[contradiction|].
inversion Bind;subst.
lazymatch goal with Sh:One=shape_of ?x,E:eval _ Yd47=Some ?x|- _=>destruct(Yfh x(eq_sym Sh))as(w& ->);destruct(YIK s _ 32 w E)as(m&Word' &Cell)end.
unfold Ya in M,Word';rewrite M in Word';injection Word' as<-.
change(Yj en msg 32=Word w)in Cell;rewrite Dest in Cell;injection Cell as<-.
exists ptr;split;[|auto];unfold Ya.
rewrite(YbQh(strlit "recipient")YYz Yob(proj1 recipient_reads_scoped)Yepj(proj2 recipient_reads_scoped) (set_var(strlit "recipient")(ValWord ptr)s)u q C R2 Mark).
apply YaS.
Qed.
End Qb3H.
Module Qb3I.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaO Qax.
Local Opaque Yh evaluate.
Import words.
Import extra.
Import QvC Qyd Qgg Qga QbI QU QGn QQ QG QbC Qam.
Local Abbreviation addr:=(strlit "addr").
Definition read_mark q:=Yepg Qgg.Ysw q||Yepg block_reads q.
Definition read_helpers:=map strlit["ext_code_of";"is_account_alive";"get_account";"get_account_optional";
"get_pre_state_account";"get_pre_state_account_optional";"record_pre_state_read";"account_has_storage";"account_deployable"].
Definition Yepl f:=existsb(fun k=>bool_decide(k=f))read_helpers.
Definition Yepm f:=(Yob f||Ycwi f) &&negb(Yepl f).
Definition Yepn(args:list(exp 64)):=match args with|[Var Local k]=>bool_decide(k=addr) |_=>false end.
Definition Yepo f args:=Yepm f|| (Yepl f&&Yepn args).
Fixpoint read_path_check(p:prog 64) :=match p with|Dec name _ _ q=>negb(bool_decide(name=addr)) &&read_path_check q|Seq a b=>framed addr a&&read_path_check a&&read_path_check b|If _ a b=>read_path_check a&&read_path_check b|While _ b=>framed addr b&&read_path_check b|DecCall name _ f args q=>negb(bool_decide(name=addr)) &&Yepo f args&&read_path_check q|Call(Some(_,Some _))_ _=>false|Call _ f args=>Yepo f args|_=>true end.
Example read_helpers_closed:forallb(YaG read_mark Yepm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yepp f:=match FLOOKUP Yh f with|Some([(key,One)],(p,sh))=>bool_decide(key=addr) &&read_path_check p|_=>false end.
Example read_helpers_checked:forallb Yepp read_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yepq f:Yepl f=true ->exists p sh,FLOOKUP Yh f=Some([(addr,One)],(p,sh)) /\read_path_check p=true.
Proof.
intros Name;unfold Yepl in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof read_helpers_checked as All;rewrite forallb_forall in All;specialize(All f In).
unfold Yepp in All.
destruct(FLOOKUP Yh f)as[[params[p sh]]|];try discriminate All.
destruct params as[|[key shape]rest];try discriminate All;destruct rest;destruct shape;try discriminate All.
apply andb_true_iff in All as[Eq Check];apply bool_decide_spec in Eq;subst key;eauto.
Qed.
Lemma Yepr {F}(x:state 64 F)f body ls rt w key:code x=Yh ->Ya x key w ->Yepl f=true ->QJ.entry_call x f[Var Local key]body ls rt ->read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name(vs&A&L&Tick).
destruct(Yepq f Name)as(p&sh&Fn&Check).
cbn[extra.OPT_MMAP eval]in A;rewrite Word in A;injection A as<-.
rewrite C in L;destruct(Yd2 f addr _ body ls rt p sh Fn L)as(v&E&Local& ->).
injection E as<-;exact(conj Check Local).
Qed.
Lemma Yeps {F}(x:state 64 F)f args body ls rt w:code x=Yh ->Ya x addr w ->Yepl f=true ->Yepn args=true ->QJ.entry_call x f args body ls rt ->read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name Arg;destruct args as[|e rest];[discriminate Arg|].
destruct e;try discriminate Arg.
cbn[Yepn]in Arg;match type of Arg with context[match ?where_ with _=>_ end]=>destruct where_;try discriminate Arg end.
destruct rest;try discriminate Arg.
apply bool_decide_spec in Arg;subst;exact(Yepr x f body ls rt w addr C Word Name).
Qed.
Lemma Yept {F}(x:state 64 F)f args body ls rt w:code x=Yh ->Ya x addr w ->Yepo f args=true ->QJ.entry_call x f args body ls rt ->excludes_site read_mark Yepm body=true \/(read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w).
Proof.
intros C Name E En;apply orb_true_iff in E as[Out|Known].
- left;exact(Yer _ _ read_helpers_closed _ _ _ _ _ _ C En Out).
- apply andb_true_iff in Known as[H A];right;exact(Yeps x f args body ls rt w C Name H A En).
Qed.
Theorem Yepu {F} root(start:state 64 F)w:code start=Yh ->read_path_check root=true ->Ya start addr w ->forall target s,reached root start target s ->read_mark target=true ->Ya s addr w.
Proof.
intros Code Checked Named target s Reach Observe.
assert(Path:excludes_site read_mark Yepm target=true \/
(read_path_check target=true/\Ya s addr w)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YP _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YDu _ _ read_helpers_closed _ _ _ _ C Step Closed)|].
destruct Step;cbn[read_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. unfold Ya in*;rewrite(Ybi _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- destruct kind as[[dst[handler|]]|];[discriminate Check| |];eapply Yept;eauto.
- eapply Yept;[exact C|exact Bound| |eassumption];tauto.
- right;split;[tauto|exact Bound].
- right;split;[cbn[read_path_check];apply andb_true_iff;tauto|].
unfold Ya in*;rewrite(Ybi _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaU _ _ read_helpers_closed target s target s(YP _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.
Example deploy_read_path:read_path_check(Yi guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb3I.
Module Qb3J.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qam Qt4 Qb3I QJ Qaf Qyd Qgg QaA8 Qax QN QT QbF QdB QacH Qga Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yepv(q:prog 64):=match q with|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "daddr") &&bool_decide(name=strlit "ext_code_of")
|_=>false end.
Example delegated_key_call_check:forallb(YaG Yepv Yob)(functions guestAst)=true/\
scoped_slot(strlit "daddr")Yepv Yob Ykt=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yepw {F}(copied u:state 64 F)q key:code copied=Yh ->Ya copied(strlit "daddr")key ->reached Ykt copied q u ->Yepv q=true ->Ya u(strlit "daddr")key.
Proof.
intros C Word At Mark;unfold Ya.
rewrite(YbQh(strlit "daddr")Yepv Yob(proj1 delegated_key_call_check)Ykt(proj2 delegated_key_call_check)copied u q C At Mark);exact Word.
Qed.
Theorem Yepx {F}(copied u a:state 64 F)q body ls rt tab key top owns:code copied=Yh ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n top ->reached Ykt copied q u ->Yepv q=true ->QJ.entry_call u(strlit "ext_code_of")[Var Local(strlit "daddr")]body ls rt ->reached body(set_locals ls(dec_clock u))(YkA tab)a ->
(tab=Ysw \/tab=block_reads) ->Ya a(strlit "addr")key/\Yb6 20(Yah owns key top)key.
Proof.
intros C D Al Fit At Mark En It Cases.
pose proof(Yepw copied u q key C D At Mark)as Word.
pose proof(YP _ _ C _ _ At)as Cu.
destruct(Yepr u(strlit "ext_code_of")body ls rt key(strlit "daddr")Cu Word eq_refl En)as(Check&Bind).
split.
- apply(Yepu body(set_locals ls(dec_clock u))key Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
- split;[pose proof(w2n_lt top);lia|exact(YrX key top owns Al Fit)].
Qed.
End Qb3J.
Module QHU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYO Qbg QZ QaF Qac Qaa Qad QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb3C QOv Qn1 QeJ QfG QaR Qic QfJ Qaq Qga QBc QrE QVq Qb3E QcR QdT Qb0I Qjn QbP Qg2 Qa2 Qae QbA Qa9 QJs QJx Qt4 Qb3F.
Definition Yepy p:=Ylr p|| (YWr p||Y27 p).
Definition Yepz f:=YbRI f||bool_decide(f=strlit "alloc") ||arithmetic_reader 8 f.
Definition outside_copy f:=Yepz f&&negb(bool_decide(f=strlit "memcpy")).
Definition copy_leaf(p:prog 64):=YU6 p&&bool_decide(p=Yy8).
Definition dispatch_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Definition Yeq0 p:=forallb(fun key=>call_global_check key(preserves_key key 4)p)(strlit "heap_ptr"::dispatch_names).
Example fee_names_checked:Yeq0(Yi guestFn_charge_gas)=true/\Yeq0(Yi guestFn_charge_state_gas)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yeq1 {F}(x z:state 64 F)f args body ls rt r:code x=Yh ->Yo4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->forall key,List.In key(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)key=FLOOKUP(globals x)key.
Proof.
intros C Fee(vs&Args&Lookup&Tick)Run key I.
assert(Check:Yeq0 body=true).
{ unfold Yo4 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- pose proof(Yaj x _ _ _ _ _ _ _ _ C(eq_refl:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))Lookup)as ->;exact(proj1 fee_names_checked).
- assert(Fn:FLOOKUP Yh(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;exact(proj2 fee_names_checked). }
unfold Yeq0 in Check;rewrite forallb_forall in Check.
exact(YbI key _(Ybx key 4)body(Check key I)(set_locals ls(dec_clock x))z r C Run).
Qed.
Import Qb3G Qb3H Qb3J.
Definition Yeq2(q:prog 64):=match q with|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition Yeq3(q:prog 64):=match q with|Call _ name[Var Local k]=>bool_decide(name=strlit "warm_address") &&bool_decide(k=strlit "daddr")
|_=>false end.
Definition Y1h q f:=negb(YxM f) ||bool_decide(f=strlit "compute_jumpdests") ||YYz q||Yeq2 q.
Definition YMz q f:=negb(YxM f) ||Yepv q||Yeq3 q.
Example dispatch_phase_plans:site_invariant_check(fun q=>copy_leaf q||Yepy q)(fun q f=>outside_copy f&&Y1h q f)YaI=true/\
site_invariant_check(fun q=>false||Yepy q)(fun q f=>outside_copy f&&YMz q f)Ykt=true.
Proof.
vm_compute;split;try reflexivity.
match goal with|-context[?d(?left= ?right)]=>destruct(d(left=right));[reflexivity|congruence]end.
Qed.
Import Qbb QiI QbF.
End QHU.
Module Qb3K.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QcN QiG.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=
(Y7 s bs tx msg fence first owns/\
YT1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h parts records zones=>if warm then Ycx parts records zones packet bytes/\YAN s h parts records zones msg
else Ycx parts records zones packet bytes)).
Theorem Yeq4(warm:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->mapped s ->registered_by_mode warm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->registered_by_mode warm t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros OldPrefix M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Extra&IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzp s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Away).
destruct(Ycw s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcM t top dir parts records zones).
{ eapply(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(Yu2 s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(Ynk s hp dir parts records zones Dir b k Piece)as(_&_&End);apply Keep;lia. }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Yde s hp index b k Ready S).
destruct Ready as(Base&W&Wide&Live);pose proof(Yhi s hp _ _ _ _ Live Base Wide b k S)as(_&_&End);apply Keep;lia. }
assert(ExtraT:(if warm then Ycx parts records zones packet bytes/\YAN t top parts records zones msg
else Ycx parts records zones packet bytes)).
{ destruct warm;[destruct Extra as(Packet&Heat);split;[exact Packet|]|exact Extra].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(Yeb7 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YlA s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkI;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
Qed.
Theorem Yeq5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof. apply(Yeq4 false). Qed.
End Qb3K.
Module Qb3L.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab Qd6 Qn0 QfG Qag QRu.
Local Abbreviation allocation:=(YhH false).
Import Qb37 Qb36 Ql7.
Theorem Yeq6 {F}(s t:state 64 F)msg hp(top:word 64)index warm:YbA s msg ->Yo s hp ->w2n msg+176<=w2n hp ->w2n hp<=w2n top ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaB s hp index ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybd s hp r) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YB msg 176 a ->memory t a=memory s a) ->
(forall b k a,YZ index b k ->YB b k a ->memory t a=memory s a) ->
(forall r,List.In r warm ->forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YbA t msg.
Proof.
intros S Ptr Limit Grow Name Nt Ready Bound Live Dom Byte Msg Ix W.
refine(Yep0 s t msg hp top index index warm S Ptr Limit Name Ready(eq_trans Nt Name)_ eq_refl(or_introl eq_refl)Bound _ Live _).
- destruct Ready as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes index)_ Old Grow Fit eq_refl Dom Byte Ix).
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Msg)|exact Bound].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Live r I)as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(YlA s t hp top _ _ _(table_lanes r)_ Old Grow Fit eq_refl Dom Byte(W r I)).
Qed.
End Qb3L.
Module Qb3M.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab Qd6 Qn0 QfG Qag QRu.
Local Abbreviation allocation:=(YhH false).
Import Qb37 Qb36 Ql7 Qb3L Qa6 QgJ.
Theorem Yeq7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Yak bs tx ->w2n key+52<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n key \/w2n key+52<=w2n a ->memory t a=memory s a) ->YbA t msg.
Proof.
intros owns key((h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More) &hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable(Before&After)Early Names Dom Byte W.
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
refine(Yeq6 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name ltac:(now rewrite Names)Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L E];apply W;right;lia.
- intros b k a Seg[L E];pose proof(Yde s hp index b k Ready Seg);apply W;right;lia.
- intros r I b k a Seg[L E];apply W;destruct(proj2(proj1 Gr r(in_or_app _ _ _(or_intror I)))key 64 b k Own Seg);[right|left];lia.
Qed.
End Qb3M.
Module Qb3N.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab Qd6 Qn0 QfG Qag QRu.
Local Abbreviation allocation:=(YhH false).
Import Qb37 Qb36 Ql7 Qb3L.
Theorem Yeq8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)lo:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Yo s hp ->w2n hp<=w2n top ->lo<=w2n bs ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory t a=memory s a) ->YbA t msg.
Proof.
intros owns(Rt&h&parts&records&zones&old&fresh&index&Ph&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)S H Grow Low IxLo Before Hi Nt Dom Byte Keep.
destruct Rt as(h0&os&fs&ws&P0&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&More).
unfold Yo in H,Ph,P0;rewrite H in Ph,P0;injection Ph as<-;injection P0 as<-.
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
refine(Yeq6 s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L U];apply Keep;try lia;right;lia.
- intros b k a Seg[L U];pose proof(Yde s hp index b k Ready Seg).
apply Keep;try lia;destruct(Scratch buf 64 b k(conj eq_refl eq_refl)Seg);[right|left];lia.
- intros r I b k a Seg[L U];destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as((Base&W&Wide&Live) &Avoid).
destruct(Ycw s hp _ _ _ _ Live Base Wide b k Seg)as(Lb&Min&End).
pose proof(Avoid _ _ _ _ Prefix Seg)as Pos;unfold YV in Pos;change(w2n(n2w 88:word 64))with 88 in Pos.
apply Keep;try lia;destruct(Avoid _ _ _ _ Buf Seg);[right|left];lia.
Qed.
End Qb3N.
Module Qb3O.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL QfG Qb3N.
Theorem Yeq9 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbA en msg ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YbA last msg.
Proof.
intros owns D start At Nib lo L F I U P Inv Before HiBuf Stable Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeq8 en last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp lo Inv Stable Hp(N.le_refl _)L I Before HiBuf _ Dom Byte _).
- exact(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- intros a Low End _;exact(Old a Low End).
Qed.
End Qb3O.
Module Qb3P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN QC9 Qcy Qc1 QyE Qc4 Qdx Qeu.
Import panSem.
Import Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav.
Import Qi3 QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import Qag Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw Qqs Qvr QgP QzG Q4g Qzk QeA QfH QaP QaZ Qkx QqJ QwG QaU.
Import list.
Import extra.
Import QaEu QC9 Qam QY QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz QG Qaa QQ QdJ Qbr QU Qbb QaP QgO Qad QDq QbG Qya Qai QbE QyF Qvu QfZ Qvr Qi0 QDw QQv Qbu QQ7 QiV QaK Qaj QaYU Qga Qau QZ Qae Qav.
Import SourceSemantics.
Import Qzv Qb4 Qau QaU Qaa QrE QaEx Qkx.
Import Qc1 Qeu Qcw QfZ QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq QZ Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qdi QfF Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 QvB Qfn QaX QiH QaW QgI QcD Qbe QQ7 QbX QdN Qbu Qao Qaf Qah Qbt QjO QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc Qam QY QcG Qbv QaK QaYR QUh QeL Qa7 Qcz Qii Quf Qab QQv QwY Qdm Qai.
Import Qcy QeK QAe Qag.
Import Base.
Import QlU QOh Qb8 QcF Qne Qcz Qcy Qcn QaM Qai QaS Qag Qax QfB QQ QG QJ Qaf QN QT Qbj Qab Qaa Qaj Qav Qae Qau Qad Qan QdD QaWw QCP QzG.
Import panLang.
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
 
Local Transparent evaluate Yh guestAst.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YeqA {F} mark parent(wrapper u:state 64 F)q:YpW mark parent ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)root_read=true ->mark root_read=false ->collect_sites(Yi4 mark)root_read=[] ->code wrapper=Yh ->reached root_read wrapper q u ->mark q=true ->exists x,reached root_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Yf2 mark _ _ D P root_read wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C Visit Here)as I.
unfold YeY in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN3(Yi4 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YeqB {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycwe name n seq in
YpW mark seq ->YpW seqmark bind ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)root_read=true ->excludes_site(YhY seqmark(Yi4 seqmark))(fun _=>true)root_read=true ->mark root_read=false ->seqmark root_read=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaG allocmark QcG.writer_family)(functions guestAst)=true) ->collect_sites(Yi4 mark)root_read=[] ->collect_sites(Yi4 seqmark)root_read=[] ->YC0 root_read=true ->tail<>call ->Yi guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yh ->Yo wrapper base ->w2n base<=w2n Yz ->reached root_read wrapper call caller ->exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yz.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(YeqA mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(YeqA seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yph allocmark root_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YP _ _ C _ _ Alloc)as Ce.
unfold bind,Ycwe in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yew in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Theorem YeqC {F}(wrapper caller:state 64 F)base:code wrapper=Yh ->Yo wrapper base ->w2n base<=w2n Yz ->reached root_read wrapper YJ5 caller ->exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
apply(YeqB wrapper caller base YJ5 hash_tail(strlit "h")32 hash_site YbpH YbpI);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem YeqD {F}(wrapper caller:state 64 F)base:code wrapper=Yh ->Yo wrapper base ->w2n base<=w2n Yz ->reached root_read wrapper YvV caller ->exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yz.
Proof.
apply(YeqB wrapper caller base YvV decode_tail(strlit "a")56 YHt YcNm YcNn);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
 
Local Transparent evaluate Yh guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh.
Local Opaque Yh.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Example only_witness_hash_sr:forallb(YaG YbpJ Yob)(functions guestAst)=true/\excludes_site YbpJ Yob root_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma YeqE {F}(en s:state 64 F)p args:code en=Yh ->reached root_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_witness_hash_sr)_ _ _ _ C(proj2 only_witness_hash_sr)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpJ ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YeqF {F}(start en:state 64 F)base addr p args initial:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->Yo en base ->w2n base<=w2n Yz ->w2n addr+8<=w2n base ->w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->YcF root_read en(YmB addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=YiE addr initial).
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
pose proof(YeqE en s p args(YP _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y7Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ynd 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YeqC en s base(YP _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbpN start s YJ5 M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpF=Some vs)in A;cbn[YbpF extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybmn entry t Yc9 Yc8 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yx3,Yin,YnF;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
 
Local Transparent evaluate Yh guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh.
Local Opaque Yh.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YeqG {F}(start wrapper s:state 64 F)base p args b ls rt:code start=Yh ->reached QG.entry_call start root_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->reached root_read wrapper p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yz.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(Yn _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YHt p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(YeqD wrapper s base(YP _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yi guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite<-Vals in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
Theorem YeqH {F}(start wrapper s:state 64 F)base lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start root_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->reached root_read wrapper YvV s ->lower<=clock s ->exists hp fp sp,YaK s hp fp sp/\ Ybz hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y8 s).
{ refine(YkO YHt start s YvV lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yph YHt root_read wrapper s YvV(w2n base)decoder_call_allocations(YP _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem YeqI input ctxt s0 k(en last:state 64 _)base a lower result site args initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YN site(strlit "decode_account_from_leaf")args ->YcF root_read en(YmB a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
destruct(YeqG start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YHt site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Ywm _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(YeqH start en u base lower M(Yae _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(Ycwr start u t YvV args b ls rt r a out M(Yae _ _ _ D)All Here Enter(YZG input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold YmB in*;rewrite Cell;exact Prior.
Qed.
 
Local Transparent evaluate Yh guestAst.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YeqJ f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition YeqK f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check_sr:YeN Ylr(call_frame_check YeqJ YeqK 16 16)root_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeqL:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition YeqM f:=existsb(fun g=>bool_decide(f=g))YeqL.
Definition YeqN {F}(s:state 64 F)(a:word 64):=
(forall p f args,YeqJ f=true ->YN p f args ->YcF root_read s(YmB a(memory s a))p f args) /\
(forall p st f args b ls rt,reached root_read s p st ->YN p f args ->YeqK f=true ->QJ.entry_call st f args b ls rt ->Ye0 b(set_locals ls(dec_clock st))a).
Lemma YDL {F}(s t:state 64 F)a rv:code s=Yh ->YeqN s a ->evaluate(root_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:Yd0 root_read s(YmB a(memory s a))root_read).
{ apply(Yyp root_read s(YmB a(memory s a)) (Yw5 a(memory s a))Ylr(call_frame_check YeqJ YeqK 16 16));[| |exact witness_row_check_sr].
- intros q Pure u o z Site In E _;apply(Yw5 a(memory s a)u z);[|exact In].
exact(Ydq _(@Yhb F)q Pure u z o(YP _ _ C _ _ Site)E).
- intros p f args Good Here;exact(YbpP YeqJ YeqK 16 root_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
 
Local Transparent evaluate Yh guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yh.
Local Opaque Yh.
Open Scope N_scope.
Lemma YeqO {F}(en s:state 64 F)p args:code en=Yh ->reached root_read en p s ->YN p(strlit "key_to_nibbles")args ->args=YboR.
Proof.
intros C At Here;pose proof(YaU YboS Yob(proj1 dispatch_key_arguments)root_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboS]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YOW)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma YeqP {F}(en s:state 64 F)site args b ls rt buf addr:code en=Yh ->reached root_read en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaH=Some(ValWord buf) ->w2n buf+64<=w2n addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(YeqO en s site args C At Here)as ->.
change(FLOOKUP(globals s)YOW=Some(ValWord buf))in Buf.
cbn[YboR extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboQ _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key_sr:forallb(Qag.entry_ok YaH YeqM)(functions guestAst)=true/\keeps_key YaH YeqM root_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yh.
Theorem YD1 input ctxt s0 k en last base nib a lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YeqN en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YeqJ in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(YeqF start en base a p args(memory en a)M(Yae _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(YeqI input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yal YaH YeqM(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as K.
apply(YeqP en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
 
Local Transparent evaluate Yh guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Example witness_decode_keeps_cache_pointer_sr:keeps_key(strlit "ws")Ynm root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeqQ input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys root_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo en base ->w2n hp<=w2n base<=w2n Yz ->Yba start ws ->YbX en hp ws item ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yo last stop/\ w2n base<=w2n stop<=w2n Yz/\ YbX last stop ws item/\
(forall lo hi,YFJ en ws hp lo hi ->YFJ last ws hp lo hi) /\
YV3 start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YP _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(Ykk input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(Yhw root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yar _ _(proj1 decoder_keeps_ws) (root_read,en)Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YV3 start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YDL en last addr ret Ce);[|exact Run].
exact(YD1 input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YB8 en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Ycph en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qb3P.
Module Qb3Q.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qb3P.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key YqG)(functions guestAst) &&keeps_key key YqG after_block_read&&keeps_key key YqG(Yi guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop):
(body=after_block_read \/body=Yi guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YDL en last x rv C);[|exact Run].
apply(YD1 input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yhw body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygg en).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeq4 warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g YqG body=true)by(destruct Kind as[->| ->];assumption).
exact(Yar _ _ G(body,en)C K _ _ Run).
Qed.
Theorem Y4N input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)nib rv(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof. apply(account_witness_mode true after_block_read);now left. Qed.
Theorem YeqR input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intro owns;apply(Y4N input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv owns).
left;left;left;unfold Ybq;right;right;right;right;right;auto.
Qed.
End Qb3Q.
Module QTm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii Qaz QEH QbT QxR.
Local Transparent Yh.
Import QlU QdD.
Theorem Yk5 input ctxt s0 k init en p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas init ->reached Yas init p en ->FLOOKUP(globals en)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Init At.
assert(C:code start=Yh)by(change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)).
destruct output_workspace_checks as(_&_&_&Closed&Root&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Root Bad Init)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Reach)Stable(Yn _ _ _ _ _ _ Sub At))).
exact(Y3n input ctxt s0 k st D Reach).
Qed.
End QTm.
Module Qb3R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb3O Qb3Q Qcy QsO Qai Qgc Qgn QOL Qcz Qan QdD QTm QuU QQK QdX Qawi Qfb QqJ Qkx QCe Qbn.
Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ybc start pl ->exists nib,FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Path To))as Later.
destruct(YEv input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Yk5 input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma Y2B {F}(en z:state 64 F)r:code en=Yh ->evaluate(after_block_read,en)=(r,z) ->YaX r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag v|]|];try contradiction.
- now exists v.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjE(after_block_read,en)C ltac:(vm_compute;reflexivity)_ _ E v eq_refl).
- change(evaluate(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),en)=(None,z))in E.
destruct(YBG _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&b&ls&rt&val&mid&last&_&_&_&_&_&_&Tail&_).
exfalso;exact(YeK9 _ _ _ Tail).
Qed.
Theorem YeqS input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yah base packet stop b len ->owns b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(r,z) ->YaX r ->lower<=clock z ->scan en ->scan z/\forall a,Yiy pl bo a ->memory z a=memory en a.
Proof.
intros base scan Sub D start At Nib NB SB Pbs Bbo Bar Floor Before Buf Pl Bo U P Run Flow Cut(Gr&Ix).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ At)as C.
destruct(Y2B en z r C Run Flow)as[v ->].
split;[split|].
- refine(Y4N input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns _ D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P Gr Run Cut).
apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto.
- refine(Yeq9 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P _ Before Buf Ix Run Cut).
exact(conj(YdY en bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- destruct(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&End&Top&_).
intros a A;assert(Bounds:w2n pl<=w2n a/\w2n a+8<=w2n h).
{ destruct A as[L|[Lo Hi]];[|lia];destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
apply(YjW en z a v C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en z h nib a lower v D At Ptr Max ltac:(lia)Nib);try assumption;lia.
Qed.
Theorem YeqT input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah(fun b len=>base b len \/(b=bo/\len=Yc6 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(r,z) ->YaX r ->lower<=clock z ->scan en ->scan z/\forall a,Yiy pl bo a ->memory z a=memory en a.
Proof.
intros base owns scan.
apply(YeqS input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r owns).
intros b len[I|I];[left;now left|now right].
Qed.
End Qb3R.
Module Q9l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Fixpoint phrase_tree_check(phrase:prog 64->bool)(leaf:funname->bool)(fuel:nat)f:bool:=if leaf f then true else if arithmetic_reader 8 f then true else match fuel with|O=>false|S n=>match FLOOKUP Yh f with|Some(_,(body,_))=>YeN(fun q=>phrase q||Ylr q) (phrase_tree_check phrase leaf n)body|None=>false end end.
Theorem YeqU {F} root(start:state 64 F)(P:state 64 F->Prop)lower phrase leaf:mapped start ->
(forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached root start q u ->evaluate(q,u)=(r,z) ->YaX r ->lower<=clock z ->P u ->P z) ->
(forall q f xs u b ls rt r z,leaf f=true ->reached root start q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z) ->forall fuel q f xs u b ls rt r z,phrase_tree_check phrase leaf fuel f=true ->reached root start q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z.
Proof.
intros M Same Atom Terminal;induction fuel as[|n IH];intros q f xs u b ls rt r z Pass At Here Enter call Eval Flow Cut Live;cbn[phrase_tree_check]in Pass;destruct(leaf f)eqn:Base in Pass;try solve[exact(Terminal _ _ _ _ _ _ _ _ _ Base At Here Enter Eval Flow Cut Live)].
all:pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
all:destruct(arithmetic_reader 8 f)eqn:Read in Pass;try solve[destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(YbV 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live)].
- discriminate Pass.
- destruct(FLOOKUP Yh f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YbN root start q u f xs p ls rt At Here Enter)as Root;fold call in Root.
assert(Plan:Yd0 p call P p).
{ refine(YZR p call P _(phrase_tree_check phrase leaf n)p Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test(Yn _ _ _ _ _ _ Root V)Run Out ltac:(lia)Old). }
pose proof(path_mapped p call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(Ydq no_reads Yhb a Good s t o(proj1 Ms)Run)D B Old).
- intros a name args Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbN p call a s name args body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(IH _ _ _ _ _ _ _ _ _ Good(Yn _ _ _ _ _ _ Root V)H En Run Out ltac:(lia)
(Same s entry(path_mapped p call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
Definition YeqV:=phrase_tree_check(fun _=>false).
Definition YeqW {F} root(start:state 64 F)P lower leaf M Same:=YeqU root start P lower(fun _=>false)leaf M Same(fun q u r z Bad=>ltac:(discriminate)).
End Q9l.
Module Qb3S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Q9r QQq QEA QvJ Q5O QgN Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QgJ Qbb.
Lemma YeqX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->YdH s t(w2n(YE bs))52 ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Lo Roof Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof(Y4k s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);[left|right];lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
intros b len a Seg[L Top];pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Sep.
unfold YV in Sep;apply Keep;lia.
Qed.
Theorem YeqY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YfR s tx(YE bs) ->YbZ s bs tx ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->YdH s t(w2n(YE bs))52 ->YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Lo Roof Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YeqX s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Lo Roof Keep)as(Cs&Cr).
destruct(YeqX s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Lo Roof Keep)as(As&Ar).
destruct(YeqX s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Lo Roof Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3S.
Module Qb3T.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm.
Lemma YeqZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp q r spec:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->List.In spec tx_rows ->Yan s tx(record_offset spec)(Yx q) ->YaP s hp q ->Yan s bs 72(Yx r) ->YaP s hp r ->Yaw(YZ q)r/\w2n bs+80<=w2n(Yx r).
Proof.
intros(h&old&fresh&H&Al&Lim&BsLo&TxLo&BG&TG&Block&Tx&ND&Group&Bounds)Ptr In Sq Rq Sr Rr.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block Mem)as(pre&ab&post&Eo&Sb&_).
destruct(Ybn s tx _ fresh spec Tx In)as(pr&aq&ps&Ef&Sa&_).
assert(Ib:List.In ab(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Iq:List.In aq fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In aq(old++fresh))by(apply in_or_app;auto).
pose proof(Y4k s hp _ _ Group)as Gr.
destruct(proj1 Gr ab Ib)as(Rb&Away).
assert(Eb:r=ab)by(apply(Ya8 s hp hp r ab(proj1 Rr)Rb);pose proof(proj2 Sr);pose proof(proj2 Sb);change(record_offset YaF)with 72 in*;congruence).
assert(Ea:q=aq)by(apply(Ya8 s hp hp q aq(proj1 Rq)(proj1(proj1 Gr aq Ia)));pose proof(proj2 Sq);pose proof(proj2 Sa);congruence).
subst r q;split.
- apply(proj2 Gr ab aq Ib Ia);intro Same.
assert(Cut:old++fresh=pre++ab::(post++fresh))by(rewrite Eo,<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx ab)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(O:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[L|L];change(w2n(n2w 88:word 64))with 88 in*;destruct Rb as(Base&_);unfold sourceBase in Base;lia.
Qed.
End Qb3T.
Module Qb3U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QTb Qcp QaA QjS Qp2 Qacz QuY QnQ QtF.
Theorem Yeqa {F}(s t:state 64 F)owner hp item off name key:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner off(Yx item) ->YaP s hp item ->w2n key+Yau item+7<=w2n(Yx item) ->Ya s(strlit name)key ->evaluate(YdZ off name,s)=(None,t) ->exists stop out,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx out=Yx item/\Yau out=Yau item/\YaP t stop out.
Proof.
intros M H Al Lim Ts Slot Row Older Key Run.
destruct(Ylk s t _ name owner(Yx item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(Yib s en hp item Entry Row)as Re.
destruct(YoX en fin hp rv Me He Al Lim Body)as(_&stop&P&A&Span).
assert(Pt:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact P).
destruct(YdCu en fin hp item key _ rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Hp&_&Grown)].
- exists stop,item;split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(YqF t hp stop item(proj1 Span)(Yib fin t hp item Exit Same)).
- unfold Yo in Hp;rewrite P in Hp;injection Hp as<-.
exists stop,(relocated_row item hp ns ord);split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(Yib fin t stop _ Exit Grown).
Qed.
End Qb3U.
Module Qb3V.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm Qb3T QsV QeI Qacz Qp2 Q1J.
Theorem Yeqb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->YfR s tx(YE bs) ->YbZ s bs tx ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya1 t bs pl rows n bo arr tx log builder/\YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros M G(hc&c&Hc&Sc&Rc&Wc&Floor) ((ha&a&Ha&Sa&Ra&Wa) &hp&r&H&Sr&R&Width)Low High Addr Run.
pose proof G as(h&old&fresh&Pg&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yo in Pg,Hc,Ha;rewrite H in Pg,Hc,Ha;injection Pg as<-;injection Hc as<-;injection Ha as<-.
destruct(YeqZ s bs pl rows n bo arr tx log builder hp a r(Build_record_table 8 20 24 32)G H(or_introl eq_refl)Sa Ra Sr R)as(AwayA&Base).
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(YeqZ s bs pl rows n bo arr tx log builder hp c r _ G H Cin Sc Rc Sr R)as(AwayC&_).
destruct(Yd5G s t bs pl rows n bo arr tx log builder addr ret M G Low High Addr Run)as(Gt&Outer).
destruct(YoV s t bs(Yx r)ret(proj1 M)BG Sr Run)as(en&fin&rv&key&Entry&Exit&Key&T&K&V&Body).
unfold Ya in Key,Addr;rewrite Addr in Key;injection Key as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(Yib s en hp r Entry R)as Re.
destruct(YoX en fin hp rv Me He Al Lim Body)as(_&stop&Pf&As&Span).
assert(Pt:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Pf).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykr en fin hp r addr(n2w 1)rv(proj1 Re)He Lim Me T K V Body)as Keep.
assert(Peer:forall q,YaP s hp q ->Yaw(YZ q)r ->YaP t stop q).
{ intros q Rq Away;apply(YqF t hp stop q(proj1 Span));apply(Yeq s t hp q Rq Dom Byte).
intros b len cell Seg Word;pose proof Rq as((BaseQ&W&Str&Rep) &_).
destruct(Ycw s hp _ _ _ _ Rep BaseQ Str b len Seg)as(L&Nn&End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep b len cell L Nn End(proj1(Yfk _ _)Away b len Seg)Word). }
assert(TxSlot:forall off tab,off+8<=72 ->Yan s tx off tab ->Yan t tx off tab).
{ intros off tab Off(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite(Outer tx 72 _(or_intror(conj eq_refl eq_refl)));[exact Cell|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
split;[exact Gt|split].
- exists stop,c;split;[exact Pt|split;[exact(TxSlot 40 _ ltac:(lia)Sc)|exact(conj(Peer c Rc AwayC)(conj Wc Floor))]].
- split;[exists stop,a;exact(conj Pt(conj(TxSlot 8 _ ltac:(lia)Sa)(conj(Peer a Ra AwayA)Wa)))|].
assert(Bslot:Yan t bs 72(Yx r)).
{ destruct Sr as(D&Cell);split;[now rewrite Dom|].
assert(O:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
unfold Yj in*;rewrite(Outer _ _ _ O);[exact Cell|unfold YB;change(w2n(n2w 88:word 64))with 88;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Older:w2n addr+Yau r+7<=w2n(Yx r))by(rewrite Width;lia).
destruct(YdCu en fin hp r addr(Word(n2w 1))rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Pe&_&Grow)].
+exists stop,r;exact(conj Pt(conj Bslot(conj(YqF t hp stop r(proj1 Span)(Yib fin t hp r Exit Same))Width))).
+unfold Yo in Pe;rewrite Pf in Pe;injection Pe as<-;exists stop,(relocated_row r hp ns ord);exact(conj Pt(conj Bslot(conj(Yib fin t stop _ Exit Grow)Width))).
Qed.
End Qb3V.
Module Qb3W.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J.
Lemma Yeqc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof(Y4k s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
assert(O:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
intros b len a Seg[L Top];pose proof Ready as(Base&W&Str&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Str b len Seg)as(First&Width&End).
destruct(Apart _ _ _ _ O Seg)as[Hi|Hi];change(w2n(n2w 88:word 64))with 88 in Hi;apply Keep;lia.
Qed.
Theorem Yeqd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YfR s tx(YE bs) ->YbZ s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Yeqc s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Yeqc s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Yeqc s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3W.
Module Qb3X.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN Qb3W Qr1 QeI.
Theorem Yeqe input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys after_block_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->YfR en tx(YE bs) ->YbZ en bs tx ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YfR last tx(YE bs) /\YbZ last bs tx.
Proof.
intros D start Sys Site U P G Cache Indexes Floor Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(Ycx3 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Yeqd en last bs pl rows n bo arr tx log builder hp next G Hp H(proj1 Span)Cache Indexes Dom Byte Old).
Qed.
End Qb3X.
Module Qb3Y.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qb3V Qb3X Qr1 QeI QwN.
Definition Yeqf {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=Ya1 s bs pl rows n bo arr tx log builder/\YfR s tx(YE bs) /\YbZ s bs tx.
Lemma Yeqg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Yl t=Yl s ->Yeqf s bs pl rows n bo arr tx log builder ->Yeqf t bs pl rows n bo arr tx log builder.
Proof.
intros E(G&Cache&Ix);split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);now rewrite E|exact(conj(Yi9 s t _ _ E Cache)(YdO s t _ _ E Ix))].
Qed.
Theorem Yeqh input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yeqf st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->Yeqf last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Ypq _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exact(Yeqg st last bs pl rows n bo arr tx log builder Eq G).
- destruct(Yeqg st en bs pl rows n bo arr tx log builder Entry G)as(MarkG&Cache&Ix).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yeqb en fin bs pl rows n bo arr tx log builder target v Me MarkG Cache Ix Low High Key Mark)as Fin.
destruct(Yeqg fin before bs pl rows n bo arr tx log builder Next Fin)as(Gw&Cw&Iw).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7i input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
pose proof(Yeqe input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Cw Iw Floor Read ltac:(lia))as Both.
exact(Yeqg done_ last bs pl rows n bo arr tx log builder Exit(conj Gt Both)).
Qed.
End Qb3Y.
Module Qb3Z.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm Qb3T QsV QeI Qacz Qp2 Q1J Qb3U Qb3Y Q8C.
Theorem Yeqi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Yeqf s bs pl rows n bo arr tx log builder ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 40 "k",s)=(None,t) ->Yeqf t bs pl rows n bo arr tx log builder.
Proof.
intros M(G& (hc&c&Hc&Sc&Rc&Wc&Floor) & (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Key Run.
pose proof G as(hp&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
set(buf:=YE bs)in*.
assert(Fit:w2n buf+64<=dimword 64).
{ pose proof(proj1 Rc)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((Off&Nn&Or) &_&_&_) &_).
change(w2n buf+64<=18446744073709551616);change(w2n hp<=2952790016)in Lim;lia. }
destruct(Yd7r s t bs pl rows n bo arr tx log builder M G Fit Key Run)as(Gt&Outer).
destruct(Yeqa s t tx hp c 40 "k" buf M H Al Lim TG Sc Rc ltac:(rewrite Wc;lia)Key Run)as(stop&out&P&Al0&Grow&Same&Size&Ro).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
assert(Record:forall base len off tab,Ydo(Ybq bs pl rows n log bo arr builder tx)tx base len ->off+8<=len ->Yan s base off tab ->Yan t base off tab).
{ intros base len off tab O Off(D&V);split;[now rewrite Dom|unfold Yj in*;rewrite(Outer base len _ O);[exact V|unfold YB;destruct(Bounds _ _ O)as(_&_&Top);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
assert(TxO:Ydo(Ybq bs pl rows n log bo arr builder tx)tx tx 72)by(right;auto).
assert(BO:Ydo(Ybq bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
destruct(Ylk s t 40 "k" tx(Yx c)buf(proj1 M)TG Sc Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(Ykr en fin hp c buf(n2w 1)rv(proj1(Yib s en hp c Entry Rc))He Lim Me T K V Body)as Keep.
pose proof(Y4k s hp _ _ Group)as Gr.
assert(Member:forall base specs items spec q,(forall x,List.In x items ->List.In x(old++fresh)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->List.In q(old++fresh)).
{ intros base specs items spec q Side Re In Slot R.
destruct(Ybn s base specs items spec Re In)as(pr&actual&po&E&S0&_).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite E;apply in_elt).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 R)(proj1(proj1 Gr actual I)));pose proof(proj2 Slot);pose proof(proj2 S0);congruence).
now rewrite Eq. }
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(L:forall q,List.In q old ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
assert(Ri:forall q,List.In q fresh ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
pose proof(Member tx tx_rows fresh _ c Ri Tx Cin Sc Rc)as Ic.
assert(Peer:forall q,List.In q(old++fresh) ->YaP s hp q ->Yau q=20 ->YaP t stop q).
{ intros q Iq Rq Width;assert(Ne:Yx c<>Yx q)by(intro Eq;pose proof(Ya8 s hp hp c q(proj1 Rc)(proj1 Rq)Eq)as ->;lia).
apply(YqF t hp stop q(proj1 Grow));apply(Yeq s t hp q Rq Dom Endian);intros base len cell Seg Cont.
pose proof Rq as((B&W&Str&Rep) &_);destruct(Ycw s hp _ _ _ _ Rep B Str base len Seg)as(Low&Bytes&End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep base len cell Low Bytes End(proj1(Yfk _ _)(proj2 Gr c q Ic Iq Ne)base len Seg)Cont). }
split;[exact Gt|split].
- exists stop,out;split;[exact P|rewrite Same;split;[exact(Record tx 72 40 _ TxO ltac:(lia)Sc)|exact(conj Ro(conj(eq_trans Size Wc)Floor))]].
- split.
+exists stop,a;exact(conj P(conj(Record tx 72 8 _ TxO ltac:(lia)Sa)(conj(Peer a(Member tx tx_rows fresh(Build_record_table 8 20 24 32)a Ri Tx(or_introl eq_refl)Sa Ra)Ra Wa)Wa))).
+exists stop,b;exact(conj P(conj(Record bs 80 72 _ BO ltac:(lia)Sb)(conj(Peer b(Member bs _ old _ b L Block Bin Sb Rb)Rb Wb)Wb))).
Qed.
End Qb3Z.
Module Qb3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya1 s bs pl rows n bo arr tx log builder ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Ya1 t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd4u s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qb3S Qb3Z Qb3Y QeI Qr1 QwN.
Lemma Yeqj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Yeqf s bs pl rows n bo arr tx log builder ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yeqf t bs pl rows n bo arr tx log builder.
Proof.
intros(G&C&I)Data Dom Byte;pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
exact(conj(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)(conj(Yxf s t _ _ C Gl Dom Byte Mem)(YEz s t _ _ I Gl Dom Byte Mem))).
Qed.
Theorem Yeqk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Yeqf s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yeqf t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Ready Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(Yeqj s t bs pl rows n bo arr tx log builder Ready Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yeqj s en bs pl rows n bo arr tx log builder Ready Before De Be)as Ren.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);destruct(Yeqg en entry bs pl rows n bo arr tx log builder eq_refl Ren)as(Ge0&Ce&Ie);pose proof Ge0 as(hp&_&_&H&_);assert(Hz:Yo z hp)by(unfold Yo;rewrite Gz;exact H);pose proof(YeqY entry z bs pl rows n bo arr tx log builder hp hp Ge0 H Hz(N.le_refl _)Ce Ie(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Lo Floor Around)as Both;pose proof(Y4O entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(Yeqi u mid bs pl rows n bo arr tx log builder Mu(Yeqg z u bs pl rows n bo arr tx log builder eq_refl(conj Gz0 Both))Key Write)as Gm.
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yeqj mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qb3a.
Module Qb3b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 Qb9 Qoy QnQ QTb QAu QeQ QV6 QjS Qbd Qcm Qa9 QdQ Qd4 QNG QgT QfA Qfh QD0 Qvb Qanx.
Theorem Yeql {F}(s t:state 64 F)owner hp tab stop row name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->sourceBase<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp<=w2n Yz ->record_offset row+8<=72 ->YOe row ->YAF s owner tab stop row ->Ya s(strlit name)key ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->globals t=globals s/\exists item,Yan t owner(record_offset row)(Yx item) /\
Yx item=tab/\Yau item=record_key_size row/\YaP t hp item.
Proof.
intros M Ts H Base Gap Lim Off Compat Stored Key Run.
destruct(ProofBatch0049.Qvb.YcaQ s t owner hp tab stop row name key M Ts H ltac:(unfold sourceBase in Base;lia)Gap Lim Off Stored Key Run)as(G&SlotT&_).
destruct Stored as(Slot&Span&Empty).
destruct(YcnE s tab stop row ltac:(lia)Compat Empty)as(item&Addr&Size&Str&Before).
destruct(Ylk s t _ name owner tab key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(R:Ybd en stop item).
{ change(YaB(Yl s)stop item)in Before;rewrite<-Entry in Before;destruct Before as(B&W&Wide&C);split;[exact B|split;[exact W|split;[exact Wide|now apply YJz]]]. }
assert(Root:Yd7 en(Yx item)).
{ rewrite Addr;change(Yd7(Yl en)tab);rewrite Entry;destruct Empty as(ks&ns&ord&half&_&_&Root&_);exact Root. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
rewrite<-Addr in T.
destruct(Yd6B en fin stop item _ rv R Root Me T V Body)as(_&Row).
split;[exact G|exists item;split;[now rewrite Addr|split;[exact Addr|split;[exact Size|]]]].
apply(YqF t stop hp item(proj1 Lim));exact(Yib fin t stop item Exit Row).
Qed.
End Qb3b.
Module Qb3c.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QfA Qaz QhL QgT QNG Qr1 QeI QjR QdQ Qac Qeb QaQ Qb3b QaYa Qd4 Qa9 Qcm QaW Qanx.
Theorem Yeqm {F}(start sys mid mark after:state 64 F)target lower bs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->sourceBase<=w2n bs ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->exists tx,FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\YfR after tx(YE bs) /\YbZ after bs tx.
Proof.
intros M B At U S Time Base Init(h&Ph&Floor)New E Key Mark.
destruct(YtW start sys mid lower M B At U S Time New)as(tx&Ptr&Ts&Gbs&Dmid&_&Older).
change(Yo sys h)in Ph;unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as<-.
pose proof(proj1(proj2 Init))as LowKey.
destruct(YNM start sys mid M B At New)as(owner&hp&_&Step&To&Hp&Al&Lim&Rows).
rewrite Ts in To;injection To as<-.
assert(MarkM:mapped mark)by(change(mapped(Yl mark));rewrite E;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M At))).
assert(Tm:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord tx));rewrite E;exact Ts).
assert(Hm:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
change(records_in_order(Yl mid)tx(Yab tx(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&stop&Start&Stored&Bound&More).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Yeql mark after tx hp src stop row "addr" target MarkM Tm Hm ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(8+8<=72);lia) (Qcm.tx_row_compatible row In)Stored Key Mark)as(Gl&item&Slot&Addr&Width&R).
assert(Ha:Yo after hp)by(unfold Yo;rewrite Gl;exact Hm).
assert(Ta:FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))by(now rewrite Gl).
destruct(YcxC start sys mid mark after target M B At New E Key Mark)as(o&top&src2&end2&_&_&Before&Span&_&T2&H2&_&_&Later).
rewrite Ta in T2;injection T2 as<-;unfold Yo in H2;rewrite Ha in H2;injection H2 as<-.
set(codeRow:=Build_record_table 40 52 56 8).
assert(Member:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow Member ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(One:records_in_order after tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Code|split|apply N.le_refl]).
destruct(Ydv3 after tx ct ce hp[codeRow]codeRow ltac:(lia)End(Qcm.tx_row_compatible _(or_intror Member)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
assert(Ib:Ysf mid bs)by(apply(YcnB sys mid bs Init Dmid);intros a Lo Fit;apply Older;[unfold sourceBase in Base;lia|lia]).
change(Ysf(Yl mid)bs)in Ib;rewrite<-E in Ib.
destruct(YcxE start sys mid mark after target tx M B At New E Key Mark Ts ltac:(unfold sourceBase in Base;lia))as(_&D&_&Keep).
assert(Ia:Ysf after bs)by(apply(YcnB mark after bs Ib D);intros a Lo Fit;apply Keep;[unfold sourceBase in Base;lia|lia]).
exists tx;split;[exact Ta|split].
- exists hp,c;split;[exact Ha|split;[exact Sc|split;[exact Rc|split;[exact Wc|lia]]]].
- split;[exists hp,item;exact(conj Ha(conj Slot(conj R Width)))|apply(Ydv4 after bs hp);[pose proof(proj1 Init);lia|lia|exact Ha|exact Ia]].
Qed.
End Qb3c.
Module Qb3d.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QfA Qaz QhL QgT QNG Qr1 QeI QjR QdQ Qac Qeb QaQ Qb3b QaYa Qd4 Qa9 Qcm QaW Qanx Qdy Qgh Qas Qaq Qb3c Qb3U Qb1 QLW QaRF Qa3 Qap.
Theorem Yeqn {F}(start sys mid mark after second t:state 64 F)target lower bs pl rows n bo arr tx log builder:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->sourceBase<=w2n bs ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->evaluate(Qc2.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->Yl second=Yl after ->Ya1 second bs pl rows n bo arr tx log builder ->96<=w2n target ->w2n target+24<=w2n bs ->Ya second(strlit "addr")target ->evaluate(YdZ 8 "addr",second)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros M Base At U S Time Low Init Floor New E Key Mark Frame G L Fit Addr Run.
destruct(Yeqm start sys mid mark after target lower bs M Base At U S Time Low Init Floor New E Key Mark)as(o&To&_&Acc&_).
destruct(YcxC start sys mid mark after target M Base At New E Key Mark)as(owner&hp&src&edge&Ma&_&Before&Span&Limit&Ts&H&Slot&Live&Later).
pose proof G as(h&_&_&Hg&Al&_&Bg&Tg&_&Tx&_).
change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx))in Tx;rewrite Frame in Tx;change(FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in Ts,To;injection Ts as<-;injection To as<-.
change(Yo(Yl second)h)in Hg;rewrite Frame in Hg;change(Yo after h)in Hg;unfold Yo in Hg;rewrite H in Hg;injection Hg as<-.
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Ma).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx));rewrite Frame;exact Tx).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact H).
destruct(Y2F after second tx Frame Acc)as(h&item&Ptr&Si&Row&Width);unfold Yo in Ptr;rewrite Hs in Ptr;injection Ptr as<-.
assert(Src:Yan second tx 8 src)by(change(Yan(Yl second)tx 8 src);rewrite Frame;exact Slot).
assert(Ai:Yx item=src)by(pose proof(proj2 Si)as X;pose proof(proj2 Src)as Y;congruence).
destruct(Yeqa second t tx hp item 8 "addr" target Ms Hs Al Limit Ts2 Si Row ltac:(rewrite Ai,Width;lia)Addr Run)as(stop&out&P&_&Grow&Aout&Wout&R).
destruct(Yd7b second t bs pl rows n bo arr tx log builder target Ms G L ltac:(lia)Addr Run)as(Gt&Keep).
assert(Sout:Yan t tx 8(Yx out)).
{ rewrite Aout;destruct Si as(D&V);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|unfold Yj in*;rewrite(Keep tx 72 _(or_intror(conj eq_refl eq_refl)));[exact V|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
set(codeRow:=Build_record_table 40 52 56 8).
assert(In:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow In ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(Cs:YAF second tx ct ce codeRow)by(change(YAF(Yl second)tx ct ce codeRow);rewrite Frame;exact Code).
assert(Ls:YHB second edge src 20 24)by(change(YHB(Yl second)edge src 20 24);rewrite Frame;exact Live).
pose proof(YcaP second t tx hp src edge ct ce 20 24 codeRow "addr" target Ms Ts2 Hs ltac:(unfold sourceBase in Low;lia)Before Gap ltac:(lia)ltac:(cbv[codeRow record_offset];lia)Src Ls ltac:(unfold YkF;lia)Span Cs Addr Run)as Ct.
assert(One:records_in_order t tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Ct|split|apply N.le_refl]).
destruct(Ydv3 t tx ct ce stop[codeRow]codeRow ltac:(lia)ltac:(lia) (Qcm.tx_row_compatible _(or_intror In)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
destruct(YcxF start sys mid mark after second t target lower tx hp M Base At New E Key Mark Frame Addr Run Ts2 Hs U S Time)as(H0&Old).
destruct Floor as(h&Ph&Bound);unfold Yo in H0;rewrite Ph in H0;injection H0 as ->.
destruct(Old ltac:(unfold sourceBase in Low;lia))as(_&Dom&_&Mem).
assert(It:Ysf t bs)by(apply(YcnB sys t bs Init Dom);intros a Lo BoundA;apply Mem;[unfold sourceBase in Low;lia|lia]).
assert(Co:w2n(YE bs)+59<=w2n(Yx c))by lia.
split;[exact Gt|split;[exists stop,c;exact(conj P(conj Sc(conj Rc(conj Wc Co))))|split]].
- exists stop,out;exact(conj P(conj Sout(conj R(eq_trans Wout Width)))).
- apply(Ydv4 t bs stop);[pose proof(proj1 Init);lia|lia|exact P|exact It].
Qed.
End Qb3d.
Module Qb3e.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ QaiE Qb3d QeI Qr1.
Theorem Yeqo input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st target=memory sys target/\reached(Yi guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya1 st bs pl rows n bo arr tx log builder/\YfR st tx(YE bs) /\YbZ st bs tx/\exists result,Yl result=Yl last/\Yd7d sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial Floor;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yd7e input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qvb.YcaR start sys mid mark after target M(Yae _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycvy _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:Ya1 second bs pl rows n bo arr tx log builder)by(change(Ya1(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd7b second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc5 second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st target=memory sys target)by(exact(YdbE start sys mid mark after second st target lower tx h M(Yae _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
assert(Fsite:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeqn start sys mid mark after second st target lower bs pl rows n bo arr tx log builder M(Yae _ _ _ D)Fsite U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Base Initial Floor Fresh Frame Addr Mark Entry Gs Low High SecondAddr Second)as(_&Cache&Indexes).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(conj Cache(conj Indexes(ex_intro _ result(conj Final Cont)))))))))))).
Qed.
End Qb3e.
Module Qb3f.
Import Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym QaiF QaiG QE9 Qb7 Qb3Y Qb3W Qb3e.
Theorem Yeqp input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin target=memory sys target/\reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_code)lookup/\
evaluate(Yi guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Yeqf lookup bs pl rows n bo arr tx log builder/\Yd7c sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor BlockOrder.
destruct(Yeqo input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor)as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&Cache&Ix&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yeqh input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P(conj G(conj Cache Ix))Floor Addr Low ltac:(lia)Read End)as After.
destruct(Yeqg last result bs pl rows n bo arr tx log builder Final After)as(Gr&Cr&Ir).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YYq start lookup next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:Ya1 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd4u result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(YmG input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YdbI lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yl result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(YdbG input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
pose proof(Yeqd result lookup bs pl rows n bo arr tx log builder hp next Gr Ptr Hn(proj1 Span)Cr Ir Dom Byte(fun a _=>Keep a))as Both.
exact(conj(conj Gl Both)Done).
Qed.
End Qb3f.
Module Qb3g.
Import QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QaiH QahH QaiI Qdw QiH Qb3a Qb3f Qb3Y Qb3W Qr1 QeI QaI Qby Qcx.
Definition Yeqq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
(Yao s bs pl rows n bo arr tx log builder msg fence first/\ YfR s tx(YE bs) /\YbZ s bs tx) /\
(w2n bs<=w2n(Yaa(memory s)msg 152) /\w2n bs<=w2n(Yaa(memory s)msg 160)).
Theorem Yeqr input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yj wrapper msg 24=Word target/\reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcW wrapper bs pl rows n bo arr tx log builder msg fence first/\Yeqq wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(Yeqp input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(YmG input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof(proj1 Group)as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yeqk lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
destruct(Yeqg codefin ready bs pl rows n bo arr tx log builder Frame Fin)as(Gr&Cr&Ir).
destruct(Yd7m YGu Yll Yhl ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y1k sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaO _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczU input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHU _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHU _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
destruct(YdZV _ _ _ _(Yi guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(YcvN sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdbK start wrapper msg target lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yl ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y5w ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YczZ ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
split;[exact Active|split;[split;[exact(Ycza wrapper bs pl rows n bo arr tx log builder msg hp first Active)|]|]].
- apply(Yeqd ready wrapper bs pl rows n bo arr tx log builder hp next Gr Ptr Hn ltac:(lia)Cr Ir Dom Byte);intros a _ Fit;exact(Keep a Fit).
- pose proof(proj2 P1)as FirstSlot;pose proof(proj2 P2)as OtherSlot.
unfold Yaa,Yj in*;rewrite FirstSlot,OtherSlot;cbn;lia.
Qed.
End Qb3g.
Module Qb3h.
Import Qbs Qaap QaA Qaq QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN Qc0.
Import Qard Qcp QjS Qare Qart Qars Qarr Q2M QiQ Qaru QuY QLz Qarw Qarx Qxz QbP Qarz QeE Qas0 Qjw Qew Qck QdR QaV QfZ Qou Qas1 Qas2 Qc6 Qgg QeQ Qoy Qc1 QlG Qeu Qc9 Qa9 Qav4 Q70 QrL Qab Qau QK5 Qbr QuT Qfn QmT QsL Qbf QjF Qaut QmJ Qav5 QC0 QcJ QiV QaK Qbo Qb9 QavS QavT QadM Qap QadO Qa2 QaF QnQ Qbb Qa6 Qgl QcY QhO Q68 Qbm Qbl Q73 Qbh QaI QaG Qfv Qb3g Qag QBc Qga QazN Qcc QbI.
Import QxK Qip Qdk QaS Qf4 QbH Qad ProtectedGlobal Qbu.
Definition Yeqs:=Yqn YMp(strlit "acct_new").
Lemma Yeqt:arena_check Yeqs(Yi guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Y1j {F} low:@Y7c(YaJ low)F(Yi guestFn_acct_empty).
Proof.
refine(YpQ _(YsP low)_ _ _ Yeqt).
exact(@YCP(YaJ low)(YsP low)F YMp(strlit "acct_new")(YbJD low)).
Qed.
Lemma Y1i {F}:@Y7c YER F(Yi guestFn_acct_empty).
Proof.
refine(YpQ _ Y82 _ _ _ Yeqt).
exact(@YCP YER Y82 F YMp(strlit "acct_new")YbkA).
Qed.
End Qb3h.
Module Qb3i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import Q9l.
Theorem Yequ {F}(x z:state 64 F)f args b ls rt r(P:state 64 F->Prop)lower phrase leaf n:let call:=set_locals ls(dec_clock x)in
mapped call ->
(forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached b call q u ->evaluate(q,u)=(r,z) ->YaX r ->lower<=clock z ->P u ->P z) ->
(forall q g xs u child ll sh o t,leaf g=true ->reached b call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t) ->leaf f=false ->phrase_tree_check phrase leaf(S n)f=true ->QJ.entry_call x f args b ls rt ->evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z.
Proof.
intros call Mu Same Atom Terminal Base Pass(vs&Args&Look&Tick)Eval Flow Cut Live.
rewrite(proj1 Mu:code x=Yh)in Look.
cbn[phrase_tree_check]in Pass;rewrite Base in Pass.
destruct(arithmetic_reader 8 f)eqn:Read in Pass.
{ destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(YbV 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live). }
destruct(FLOOKUP Yh f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Eq _ _;subst p|discriminate Look].
assert(Plan:Yd0 b call P b).
{ refine(YZR b call P _(phrase_tree_check phrase leaf n)b Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped b call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(Ydq no_reads Yhb a Good s t o(proj1 Ms)Run)D B Old).
- intros a name argv Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbN b call a s name argv body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeqU b call P lower phrase leaf Mu Same Atom Terminal n _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped b call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
End Qb3i.
Module QTE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QrE Q9l Qbe Qah Qac QOv Qao QaV Qbg QcR Qa2 Qag ProtectedGlobal Qb3h QxK QaM QdT Qb0I Qam.
Import Qcy Qbn Qgg Qyd.
Definition YTa(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
|_=>false end.
Lemma Y0S q:YTa q=true ->q=after_block_read.
Proof.
unfold YTa;repeat match goal with| |- context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro H;repeat rewrite Bool.andb_true_iff in H;decompose[and]H;repeat match goal with H0:bool_decide(_=_)=true|- _=>apply bool_decide_spec in H0;subst end;reflexivity.
Qed.
Definition account_leaf f:=existsb(fun k=>bool_decide(f=k))(map strlit["sk_make";"acct_empty"]).
Definition Ytm q:=YTa q||Yeph q.
Definition Yeqv q g:=account_leaf g=true \/(g=strlit "htab_set" /\exists tab,q=YkA tab).
Example account_calls_checked:forallb(phrase_tree_check Ytm account_leaf 6)
(map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeqw f:YxM f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->phrase_tree_check Ytm account_leaf 6 f=true.
Proof.
intros Pass NC NB;pose proof account_calls_checked as Pos;rewrite List.forallb_forall in Pos;apply Pos.
unfold YxM in Pass;apply existsb_exists in Pass as(g&In&E);apply bool_decide_spec in E;subst g.
cbn[map List.In]in In|-*;repeat destruct In as[<-|In];intuition congruence.
Qed.
Example empty_account_keys:forallb(fun key=>call_global_check key(preserves_key key 5)(Yi guestFn_acct_empty))dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeqx {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->QJ.entry_call x(strlit "acct_empty")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros M Enter call Eval Flow scan(Gr&Ix)Region Pl Bo.
destruct(YcD x z(strlit "acct_empty")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&Fit&End&_).
destruct(Y1j(w2n h)call z _ M(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Eval I)as(top&Top&Grow).
destruct(Y1i call z _ M(ex_intro _ h(conj Ptr Al))Eval I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YWv call z h v M Ptr Max Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
- refine(Yep1 call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h top 48 ltac:(lia)ltac:(lia)ltac:(lia)M Gr Ix Region Ptr Top Align Grow _ D B(fun a Bound _=>Keep a ltac:(lia))).
intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbI k _(Ybx k 5) (Yi guestFn_acct_empty) (Keys k K)call z _(proj1 M)Eval).
- intros a[L|[_ Bound]];apply Keep;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Import Qb3i.
Theorem Yeqy {F}(x z:state 64 F)lower site f args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->YxM f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->scan u ->scan t/\forall a,Yiy pl bo a ->memory t a=memory u a) ->
(forall q g xs u p loc sh o t,Yeqv q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->scan sub ->scan t/\forall a,Yiy pl bo a ->memory t a=memory sub a) ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros M W NC NB Here Enter call Eval Flow Cut scan Init Region Pl Bo Witness Calls.
set(P:=fun s=>scan s/\forall a,Yiy pl bo a ->memory s a=memory call a).
assert(Non:account_leaf f=false).
{ unfold YxM in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yequ x z f args body ls rt r P lower Ytm account_leaf 5 M _ _ _ Non(Yeqw f W NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros u t Mu E D B(Gr&Words).
split;[exact(Yyd u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)D B Region Gr)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(Words a A).
- intros a u o t A At Run Out Time(Gr&Words);apply orb_true_iff in A as[A|A].
+apply Y0S in A;subst a.
destruct(Witness u o t At Run Out Time Gr)as(Next&Keep).
split;[exact Next|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
+destruct(Y9L a A)as[tab ->].
destruct(YQG tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
assert(Gsub:scan(set_locals ll(dec_clock u))).
{ exact(Yyd u(set_locals ll(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu eq_refl eq_refl eq_refl eq_refl Region Gr). }
destruct(Calls(YkA tab)(strlit "htab_set")(Ym8 tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time Gsub)as(Next&Keep).
split;[|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
exact(Yyd fin(set_locals(locals u)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl eq_refl Region Next).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time(Gr&Words).
assert(Next:scan t/\forall a,Yiy pl bo a ->memory t a=memory sub a).
{ destruct(decide(g=strlit "acct_empty"))as[->|Other].
- exact(Yeqx u t xs p loc sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _(M:mapped call)At)En Run Out Gr Region Pl Bo).
- exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Gr). }
split;[exact(proj1 Next)|intros a A;exact(eq_trans(proj2 Next a A)(Words a A))].
Qed.
End QTE.
Module Q1W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3R Qcy Q9l QOv QdN Qbu Qbe QcD Qah Qac Qaa QJ Qao QaV Qbn QaU QgI QQ QG Qaf Qab Qbo Qae QcN QaR QbP QU QN QT Qaw Qad QTE Qb3h QxK QHU QdT Qam Qa2 Qag ProtectedGlobal QwG QcR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
Definition Y7e f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "ws_storage_root_of") ||bool_decide(f=strlit "acct_empty").
Example deployable_body_checked:YeN Ylr(phrase_tree_check YTa Y7e 7)deploy=true.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).
Definition Yeqz(root:prog 64):=forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->registered call ->registered z/\forall a,watch a ->memory z a=memory call a.
Definition Yer0(root:prog 64):=Yeqz root/\
(forall body x z v,(body=after_block_read \/body=Yi guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->registered z/\forall a,watch a ->memory z a=memory x a).
Definition Yer1:=Yeqz deploy.
Definition Yer2:=Yer0 deploy.
Theorem Yer3(root:prog 64)
(Checked:YeN Ylr(phrase_tree_check YTa Y7e 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry(Yi guestFn_acct_empty)s/\
exists v,evaluate(Yi guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=Yi guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yer0 root ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time(Updates&Witness)Init InitialQ.
set(P:=fun s:state 64 F=>Q s/\registered s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte(Observe& (Gr&Cat) &W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h(conj Gr Cat)Fr(or_introl Mem)Observe)|].
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y7e f=true ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe&Reg&W).
unfold Y7e in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter||apply bool_decide_spec in Storage.
+destruct(Updates site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg)as(R&K).
split;[exact(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbN root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yi guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbN root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Y1j(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top&Top&Grow).
destruct(Y1i call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YWv call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbI k _(Ybx k 5) (Yi guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(YgM call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite<-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YTa q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->YaX r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe&Reg&W);apply Y0S in Match;subst q.
destruct(Y2B x z r(YP _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:Yd0 root entry P root).
{ apply(YZR root entry P Ylr(phrase_tree_check YTa Y7e 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(Ydq no_reads Yhb p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbN root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YeqU root entry P lower YTa Y7e M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
Theorem Yer4(root:prog 64)
(Checked:YeN Ylr(phrase_tree_check YTa Y7e 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=Yi guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yer0 root ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros Frame;apply(Yer3 root Checked Q t rv).
intros s z h top Reg Heap _;exact(Frame s z h top Reg Heap).
Qed.
End Registration.
End Q1W.
Module Qb3j.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QawA Qf6 Qas Qa3 Qaq Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag QQ QG QN QT QJ Qaf QU Qae Qad Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_htab_set).
Import Q2N QWL QaI QawB Qb3 QA6.
Theorem Yer5 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall x,Ycz key(Yau dst)x ->exists b n,Ym0 owns rows b n/\YB b n x) ->w2n key+Yau dst<=dimword 64 ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB s hp dst ->Yc1 s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yud segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Ywc segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Ypc hp segments records zones more records zones/\
YaB t top(YdD dst arrays) /\Yc1 t top owns(YdD dst arrays::rows) /\
(forall r,List.In r(YdD dst arrays::rows) ->Yud more records zones r) /\
(forall b len a,Yen s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,Ym0 owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yen s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Yc1 s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCc s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ynk s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,Ycz key(Yau dst)x ->exists b n,Ym0 protected rows b n/\YB b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YeI7 s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Ywc segments hp top).
assert(Shape:more=segments \/(more=Ypn segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Ywc;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yps s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yar _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YY8 s t hp top directory segments records zones dst(YdD dst arrays)Dir(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb3j.
Module Qb3k.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QtL.
Theorem Yer6 {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:YcM s hp dir parts records zones ->Ypc hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YAN s hp parts records zones msg ->
(forall a,YB msg 176 a ->memory t a=memory s a) ->
(forall warm,List.Forall2(YaR s msg)message_access_rows warm ->(forall r,List.In r warm ->Ybd s hp r) ->forall r,List.In r warm ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->YAN t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Fields Keep.
assert(Below:forall b len,Ycx parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycx parts records zones b len ->Ycx more rs zs b len).
{ intros b len R;exact(YXC hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom Fields)|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YlA s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(Keep warm Bind(fun q J=>proj1(Items q J))r I)).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qb3k.
Module QWY.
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
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QZX QeJ Qb3k QtL Qb3K QiG.
Theorem Yer7(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->Yeoh s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp/\Yx row=dst/\YaB t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yyy s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yeb6;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yeoi s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:Yc1 s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybn s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaB s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,Ycz key(Yau item)x ->exists b len,Ym0 extended peers b len/\YB b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yau item<=dimword 64)by congruence.
destruct(Yer5 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YA2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Ywc parts hp top)in*.
set(new:=YdD item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YA2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yx item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YUA t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YV in*;tauto.
++split;[exact IndexBuf|split;[exact(YY8 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycx parts records zones b len ->Ycx more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycx parts records zones packet(w2n stop-w2n packet) ->Ycx more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yer6 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.
Theorem Yer8(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->Yeoh s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Init In Supported Slot Fit Query T K V Run.
exact(proj2(Yer7 track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M Init In Supported Slot Fit Query T K V Run)).
Qed.
Theorem Yer9(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof. intros regular base Cover Map Init In Offset;apply(Yer8 track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover Map Init In(or_introl Offset)). Qed.
Theorem YerA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof. apply(Yer9 true). Qed.
Theorem YerB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,regular b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V Run.
refine(proj1(YerA s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin Supported Slot Fit _ D K V Run)).
intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
Qed.
End QWY.
Module Qb3l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs.
Theorem YerC {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->List.In spec(block_rows++[YaF]) ->Yj s bs(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybd s h r) ->forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybn s bs _ _ spec Block Member)as(pre&target&post&Old& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(pre++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(pre++target::tail)).
{ intros q I;exact(proj2(middle_members pre tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yhx s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(pre++target::tail))by apply in_elt.
assert(Ne:Yx target<>Yx r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yx pre)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Seg)as(L&Size&Hi).
exact(Ykr s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi(proj1(Yfk _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End Qb3l.
Module Qb3m.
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
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3K QiG.
Theorem YerD(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->Yeoc s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yyy s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yeb6;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yeoe s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime&Protected).
pose proof(YerC s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:Yc1 s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybn s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybd s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(Yeod s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yer5 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YA2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Ywc parts hp top)in*.
set(new:=YdD item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YA2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YUA t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YV in*;tauto.
++split;[exact IndexBuf|split;[exact(YY8 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,Ycx parts records zones b len ->Ycx more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycx parts records zones packet(w2n stop-w2n packet) ->Ycx more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yer6 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.
Theorem YerE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->Yeoc s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof. apply(YerD true). Qed.
Theorem YerF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yh6 s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Bin Tin Sz D S Row T K V Run.
refine(proj1(YerE s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns(fun _ _ H=>H)M Init Bin D _ T K V Run)).
right;exists tr,src;auto.
Qed.
End Qb3m.
Module Qb3n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q1W QcN QaR QWY Qb3m QSn QdB QaA QbF Qar Qab QQ Qgg Qc6 QvC Qa9 QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qae Qaq QaH Qah QdT Qam QwG QcR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Qb3I Qyd Qiw Qcl Qax QwY.
Definition YerG q:=match q with|Call _ f _|DecCall _ _ f _ _=>YIS f&&negb(read_mark q)
|_=>false end.
Example deploy_reads_only:forallb(YaG YerG Ycwi)(functions guestAst)=true/\
excludes_site YerG Ycwi deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YU4(p:prog 64):=p=deploy \/p=Yi guestFn_get_account \/p=Yi guestFn_get_pre_state_account.
Lemma Y20 {F}(root:prog 64)(en u:state 64 F)key actual:YU4 root ->code en=Yh ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf2 YFT(fun _=>false)YIS Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(Yepu root en key C ltac:(destruct Source as[->|[->| ->]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold Yepg in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcNc in Args;cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[Ym8 ?f]=>destruct(YAl x f _ _ _(YP _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YUy]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem YerH {F}(root:prog 64)(s u:state 64 F):YU4 root ->code s=Yh ->reached root s setter u ->exists field holder tab key,(field=Qgg.Ysw \/field=block_reads) /\
YDU u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf2 YFT(fun _=>false)YIS Decl Parents root s u setter
C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:Ycwf args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(Ycwf args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold Ycwf in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcNa ?f ?xs=true|- _=>rewrite(YcNc f xs H)in Enter;destruct(YAl caller f setter ls rt(YP _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Definition YerI {F}(en:state 64 F)bs tx msg fence first owns:=exists key(extra:word 64->N->Prop),Ya en(strlit "addr")key/\
Y7 en bs tx msg fence first(fun b len=>owns b len \/extra b len) /\
Yb6 20(fun b len=>owns b len \/extra b len)key.
Theorem Y7a {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:YU4 root ->mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->Yeqz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched(arg&Addr&Operand)site f args x body ls rt r z ->At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbN root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerH root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Effects:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->YB b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y20 root en call arg key Source(proj1 M)Addr Inside Key)as ->;destruct Operand as(Fit&Words).
exact(Yer9 false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Build_record_table 8 20 24 32)dst arg(n2w 1)v owns Sub Mx Reg ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y20 root en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(YerD false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
YaF dst arg(n2w 1)v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity)Slot(or_introl Operand)Dst Key Val Ev). }
destruct Effects as(Final&Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b&len&O&C);exact(Keep b len a O C).
Qed.
Theorem YerJ {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(Y7a deploy);left;reflexivity. Qed.
End Qb3n.
Module Qb3o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs.
Import QSn Qtn QcQ QaxY.
Import pan_commonProps.
Import Qb35 QTJ Qcj QmQ.
Theorem YerK {F}(s t:state 64 F)bs tx msg fence first owns bound(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
(if in_block then True else row<>YvG) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YPt s tx bound ->Yj t tx 16=Yj s tx 16 ->YPt t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YU0 s t tx bound Seed D B Field);intros item Cell Ready.
exact(Yeom s t bs tx msg fence first owns in_block row dst key value ret
YvG 1%nat item bound R Member eq_refl Diff Slot Cell(YaQ s bound item Ready)M T K V Run).
Qed.
Theorem YerL {F}(s t:state 64 F)bs tx msg fence first owns bound:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->YPt s tx bound ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->YPt t tx bound.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxEnd Seed D B Keep.
apply(YU0 s t tx bound Seed D B).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 s h bound q r Rq(YaQ s bound r Ready)).
change(Yj s tx 16=Word(Yx q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Yde s bound r b len Ready Seg)as(L&H).
unfold YV in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
Lemma YOo {F}(s:state 64 F)bs tx msg fence first owns bound hp:Y7 s bs tx msg fence first owns ->Yo s hp ->YPt s tx bound ->YPt s tx hp.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_)Ptr(r&Slot&Ready).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(In:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ fs _ Tx In)as(pre&q&post&Eq& (_&Field) &_).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(Yj s tx 16=Word(Yx q))in Field.
pose proof(Ya8 s h bound q r Rq(YaQ s bound r Ready)ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L&W&S&Min&K&N&O&End&C).
destruct Rq as(_&_&_&_&_&_&_&Top&_).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End Qb3o.
Module Qb3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs.
Import QSn Qtn QcQ QaxY.
Import pan_commonProps.
Import Qb35 QTJ.
Theorem YerM {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
(if in_block then True else record_offset row<>32) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->storage_before s tx fence ->Yj t tx 32=Yj s tx 32 ->storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab&TxName& (Dom&Field) &Root&Below&End)Preserve.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybn s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(Yeom s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yx q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yx q);split;[rewrite(YB9 s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold Yd7,Yj in*.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Import Q1W QcN QaR QWY Qb3m QSn QdB QaA QbF Qar Qab QQ Qgg Qc6 QvC Qa9 QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qae Qaq QaH Qah QdT Qam QwG QcR.
Import panLang.
Import Qb3n QaU.
Import Qb3o.
Theorem YerN {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:YU4 root ->mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->forall site args x body ls rt r z,reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence/\YPt call tx bound) ->storage_before z tx fence/\YPt z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg(Storage&Account).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&_&Bl&TxFit&_).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len/\YB b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
destruct(Y7a root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
_ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_&Keep).
assert(Preserve:Yj z tx 32=Yj call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:Yj z tx 16=Yj call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbN _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerH root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&K&Val).
- rewrite Ts in G;injection G as<-;split;[exact(YerM call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YerK call z bs tx msg fence first owns bound false(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as<-;split;[exact(YerM call z bs tx msg fence first owns true
YaF dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YerK call z bs tx msg fence first owns bound true
YaF dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Account Acct).
Qed.
Theorem YerO {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:YU4 root ->mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->forall site args x body ls rt r z,reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence/\YPt call tx fence) ->storage_before z tx fence/\YPt z tx fence.
Proof. exact(YerN root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qb3p.
Module Qb3q.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qad Qb30.
Theorem YerP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:mapped s ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IndexGap)Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YJ)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(Ycw s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YJ b len Own Seg);unfold YV in Far;apply Write;lia. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yde s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YeoY s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkI s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(conj Packet IndexGap).
Qed.
Theorem YerQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->owns log YJ ->
(forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Gr&Cat)Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(YVB s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);apply Names;cbn;tauto.
- pose proof Gr as(h&os&fs&ws0&Ph&_&_&_&Tf&MF&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as<-.
refine(YerP s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop(proj1 Span)ltac:(lia)Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.
Import QDp QTJ Qtn QZ.
Theorem YerR {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:Y7 s bs tx msg fence first owns ->Yo s hp ->owns log YJ ->w2n log+YJ<=w2n tx ->w2n cap<=w2n hp ->storage_before s tx fence ->YPt s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->storage_before t tx fence/\YPt t tx cap.
Proof.
intros(h&os&fs&ws&H&_&_&Bt&Tf&MF&Ff&Fh&_&_&_&Tx&_&Group&_)Ptr
Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as<-;split.
- apply(YDo s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(YU0 s t tx cap Account Dom Byte).
+unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
+intros item Field Ready b len a Seg[Lo Hi].
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(Same:q=item).
{ apply(Ya8 s h cap q item Rq(YaQ s cap item Ready)).
change(Yj s tx 16=Word(Yx q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(Yde s cap item b len Ready Seg);apply Write;unfold YV in Far;lia.
Qed.
End Qb3q.
Module QFQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qc6 QY QT QU Qax Qak Qcl Qdu QbB Qac Qaf Qao QJ QN Qam.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition journal_set_entry(p:prog 64):bool:=match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.
Local Definition YerS(e:exp 64):bool:=match e with|panLang.Load One addr=>match addr with|Op asm.Add args=>match args with| [a;b]=>match a with|Var Global g=>match b with|Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)
|_=>false end|_=>false end|_=>false end|_=>false end|_=>false end.
Local Definition YerT key(e:exp 64):bool:=match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition YerU(xs:list(exp 64)):bool:=match xs with[field;key;value]=>YerS field&&YerT(strlit "addr")key&&YerT(strlit "a")value|_=>false end.
Local Definition YerV:=[Ya9(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition YerW(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "jset")&&negb(YerU xs)
|_=>false end.
Local Definition YerX:=Eval vm_compute in call_closure 5000[](Qdu.callees commit).
Local Definition YerY f:=existsb(fun k=>bool_decide(k=f))YerX.
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Example commit_jset_checked:forallb(YqQ journal_set_entry is_jset)(functions guestAst)=true/\
forallb(YaG(YhY journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY journal_set_entry(fun _=>false))(fun _=>true)commit=true/\
journal_set_entry commit=false/\journal_set_entry jset=true/\
forallb(YaG YerW YerY)(functions guestAst)=true/\
excludes_site YerW YerY commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_set_decl:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Local Lemma YerZ e:YerS e=true ->e=Ya9(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[YerS]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.
Local Lemma Yera key e:YerT key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.
Local Lemma Yerb xs:YerU xs=true ->xs=YerV.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[YerU];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(YerZ a Field),(Yera _ _ Key),(Yera _ _ Value).
reflexivity.
Qed.
Theorem YyK {F}(en s:state 64 F)tx:code en=Yh ->reached commit en jset s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->exists tab key value,memaddrs s(tx+n2w 16)%w/\Yj s tx 16=Word tab/\
Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Yf2 journal_set_entry(fun _=>false)is_jset Decl Parents
commit en s jset Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaU YerW YerY Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=YerV).
{ apply Yerb;destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];cbn[YerW]in Good;apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Ya9(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ya9(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcNg caller(strlit "ts")16 ptr E)as(holder&tab&T&Access&Cell& ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as<-.
destruct(eval caller(Var Local(strlit "addr")))as[key|]in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "a")))as[value|]in Args;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YP _ _ Code _ _ Path),journal_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? C Rest3];subst.
destruct(Yfh key(eq_sym B))as(k& ->).
destruct(Yfh value(eq_sym C))as(v& ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End QFQ.
Module QFt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qax Qbw QaO Qdu Qaf QJ QN.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation destroy:= (Yi guestFn_destroy_account).
Local Abbreviation account:= (Yi guestFn_set_account).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".
Local Definition journal_set_entry(p:prog 64):bool:=match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.
Local Definition outside_names:=Eval vm_compute in call_closure 5000[]
(List.map strlit["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition Yerc(e:exp 64):bool:=match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=match args with| [a] =>bool_decide(f=strlit "destroy_account")&&Yerc a| [a;_] =>bool_decide(f=strlit "set_account")&&Yerc a| [_;a;_] =>bool_decide(f=strlit "jset")&&Yerc a|_=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=negb(journal_set_entry p)&&match p with|Seq a b=>framed addr a&&follows_addr a&&follows_addr b|If _ a b=>follows_addr a&&follows_addr b|Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b|DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b|Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args|Call(Some(_,Some _))_ _|While _ _=>false|_=>true
end.
Local Definition Yerd:=match jset with|DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b|_=>false
end.
Local Example commit_key_checked:forallb(YaG journal_set_entry outside)(functions guestAst)=true/\
follows_addr commit=true/\follows_addr destroy=true/\follows_addr account=true/\
journal_set_entry jset=true/\Yerd=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example commit_key_declarations:FLOOKUP Yh(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\
FLOOKUP Yh(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\
FLOOKUP Yh(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions Yh evaluate.
Local Strategy opaque[outside].
Local Lemma Yere e:Yerc e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[Yerc].
intro E;apply bool_decide_spec in E;now subst.
Qed.
Local Lemma Yerf {F}(s:state 64 F)f args body ls rt w:code s=Yh ->forwarded f args=true ->Ya s addr w ->entry_call s f args body ls rt ->
(body=jset/\Ya(set_locals ls(dec_clock s))key w) \/
(follows_addr body=true/\Ya(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr(vs&Args&Lookup&Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;apply Yere in Arg;subst;unfold Ya in Ptr;cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
- injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,(proj1 commit_key_declarations)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2 commit_key_checked)))|].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s b)as[value|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj1(proj2 commit_key_declarations))in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2(proj2 commit_key_checked))))|].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s a)as[tab|]in Args;[|discriminate Args].
destruct(eval s c)as[value|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj2(proj2 commit_key_declarations))in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
left;split;[reflexivity|].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Local Definition Yerg {F} p(s:state 64 F)w:=
(p=jset/\Ya s key w) \/
(follows_addr p=true/\Ya s addr w) \/excludes_site journal_set_entry outside p=true.
Local Lemma Yerh {F} p(s:state 64 F)q u w:code s=Yh ->follows_addr p=true ->Ya s addr w ->child_run p s q u ->Yerg q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold Yerg.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y2o _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame&_) &Next).
right;left;split;[exact Next|].
unfold Ya;rewrite(Ybi _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst[[tag[n h]]|]]|];try discriminate Check;apply orb_true_iff in Check as[Outside|Forward].
all:try solve[right;right;eapply Yer;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(Yerf _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside&_) &_).
right;right;eapply Yer;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_&Keep) &Next).
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y2o _ _ _ _ Keep);exact Ptr.
Qed.
Theorem Yx8 {F}(en s:state 64 F)w:code en=Yh ->Ya en addr w ->reached commit en jset s ->Ya s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->Yerg p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(YP _ _ Code _ _ Reach)as C.
destruct IH as[(-> &_)|[(Follow&Same)|Excluded]].
+right;right.
assert(Desc:Yerd=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[Yerd Yi guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside&Suffix);inversion Step;subst;[|exact Suffix].
eapply Yer;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+exact(Yerh p u q v w C Follow Same Step).
+right;right;exact(YDu _ _(proj1 commit_key_checked)_ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_&Key)|[(Bad&_)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End QFt.
Module QZi.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yo s hp/\YPt s tx hp.
Theorem Yeri {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->commit_rows t tx fence/\reg t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap(Storage&hp&H&Account)Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
destruct(YyK entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yx8 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YYF commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerQ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(YerR s en bs tx msg fence first owns h log h(proj1 R)H Jown After(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty&Ready).
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:Yeoh en YvG tab).
{ apply(Yeol en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as<-;lia. }
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(Yer7 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YvG tab key val v owns
Base Me Ren Member Strong Field(proj1 Q)(proj2 Q)T K V Exec)as((hi&row&Hp&Address&New) &Rfin&Cells).
assert(Slots:forall i,i<=64 ->Yj fin tx i=Yj en tx i).
{ intros i Bound;unfold Yj;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(YerM en fin bs tx msg fence first owns false YvG tab key val v(proj1 Ren)Member
ltac:(discriminate)Field Me T K V Exec Empty(Slots 32 ltac:(lia))). }
split.
- change(commit_rows(Yl t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(Yj fin tx 16=Word(Yx row));rewrite Slots by lia;congruence.
- split;[exact(Ygb fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QZi.
Module QCI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qag Qdu QJ QN.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation move:= (Yi guestFn_move_ether).
Definition transfer_table_bindings:=List.map strlit["bs";"ts";"sk_buf";"journal";"journal_cap"].
Local Definition Yerj p:=call_closure 5000[](Qdu.callees p).
Local Definition Yerk:=Eval vm_compute in Yerj commit.
Local Definition clear_names:=Eval vm_compute in Yerj clear_storage.
Local Definition move_names:=Eval vm_compute in Yerj move.
Local Definition Yerl p allowed key:=forallb(Qag.entry_ok key allowed)(functions guestAst) &&keeps_key key allowed p.
Local Definition Yerm p(names:list funname):=forallb(Yerl p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.
Local Example transfer_bindings_checked:Yerm commit Yerk=true/\
Yerm clear_storage clear_names=true/\
Yerm move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh Yerk clear_names move_names.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Local Lemma Yern {F}(en s:state 64 F)root site names key:Yerm root names=true ->code en=Yh ->reached root en site s ->List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold Yerm in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(Yal _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.
Theorem Ym9 {F}(en s:state 64 F)root site:
(root=commit \/root=clear_storage \/root=move) ->code en=Yh ->reached root en site s ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C&D&M).
destruct Scope as[->|[->| ->]].
- exact(Yern en s commit site Yerk key C Code Visit Key).
- exact(Yern en s clear_storage site clear_names key D Code Visit Key).
- exact(Yern en s move site move_names key M Code Visit Key).
Qed.
End QCI.
Module Qb3r.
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
Import Qbr QC0 QuT QmJ QiV QdJ QmT QrL QA9 QYi QiT Qfn QaX QaN QaB Qfv Qam Qbf Qae Qbo QbP QjF QaV QaK QcJ QPV QY QQw QU Qab QZ Qau Qad QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb33 QiL QaR QiG QbF.
Import Qaut QmJ Qaap Qauu Qaq Qc0 QaA QtD Qar QFP ProtectedGlobal Qag Qa2 Qae Qad QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qn0 QaR Qys Qauw Q75 QzF QbD.
Example collision_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ys6)Yrf=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yero {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->Ybh s ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->Ymf s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->evaluate(Ys6,s)=(Some(panSem.Return rv),t) ->Y7 t bs tx msg fence first owns/\
Ymf t bs pl rows n bo arr tx log buf ws dir floor packet bytes/\
forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k 5)Ys6(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YWh ->scalar_field[]e).
{ intros d e I;cbn[YWh List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRh YWh s t packet rv Out Empty Fields Run)as(_&Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YWh List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yq in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YeFc s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+refine(YeoV s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+intros a Small;apply Keep;[lia|now left].
Qed.
End Qb3r.
Module Qb3s.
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
Import Qbr QC0 QuT QmJ QiV QdJ QmT QrL QA9 QYi QiT Qfn QaX QaN QaB Qfv Qam Qbf Qae Qbo QbP QjF QaV QaK QcJ QPV QY QQw QU Qab QZ Qau Qad QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QbI QEx QzF QbD QaC Qaw Qkr QaF2 Qtl QcD Qpc.
Local Opaque YCL create_branch Ys6 YdG YkN guestAst.
Lemma Yerp {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.
Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,Yl v=Yl u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:Ya s(strlit "out")packet.
Theorem Yerq(Q:state 64 F->Prop)t r:
(forall u v,Yl v=Yl u ->Q u ->Q v) ->evaluate(create_branch,s)=(r,t) ->finishes r ->P s ->
(forall ls rt mid val,let en:=set_locals ls(dec_clock s)in
QJ.entry_call s(strlit "account_deployable")YDS(Yi guestFn_account_deployable)ls rt ->reached create_branch s(Yi guestFn_account_deployable)en ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->clock t<=clock mid ->P en ->P mid/\Q mid/\Ybh mid) ->
(forall en mid val,reached create_branch s(Yi guestFn_process_create_message)en ->evaluate(Yi guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->clock t<=clock mid ->(forall ptr,Ya s(strlit "msg")ptr ->Ya en(strlit "msg")ptr) ->Q en ->P en ->P mid) ->
(forall en mid val,reached create_branch s Ys6 en ->Ya en(strlit "out")packet ->Ybh en ->evaluate(Ys6,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->P t/\(r=None ->Ya t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If YCL Ys6 Skip)creation_call)in*.
assert(Split:exists vs pc ls rt val mid last,extra.OPT_MMAP(eval s)YDS=Some vs/\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\
evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=YcQ s last(strlit "dep")).
{ destruct Good as[->|(v& ->)];[exact(Yhf _ _ _ _ _ _ _ Run)|exact(Ybb _ _ _ _ _ _ _ _ Run)]. }
destruct Split as(vs&pc&ls&rt&val&mid&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;set(after:=set_var(strlit "dep")val(set_locals(locals s)mid))in*.
assert(Clock:clock s<>0/\shape_of val=One/\shape_of val=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)eqn:Tick.
- destruct Good as[->|(v& ->)];discriminate Run.
- rewrite fix_clock_evaluate in Run;fold en in Run;rewrite Body in Run;destruct(_&&_)%bool eqn:B in Run.
+apply andb_true_iff in B as(A&B);apply bool_decide_spec in A,B;apply N.eqb_neq in Tick;auto.
+destruct Good as[->|(v& ->)];discriminate Run. }
destruct Clock as(Tick&Sh&Shape).
assert(Enter:QJ.entry_call s(strlit "account_deployable")YDS(Yi guestFn_account_deployable)ls rt)by(exists vs;auto).
assert(At:reached create_branch s(Yi guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time(Frame s en eq_refl Initial))as(Ok&Between&Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If YCL Ys6 Skip)after)by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If YCL Ys6 Skip).
assert(Guard:exists w,eval after YCL=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after YCL)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v& ->)];discriminate Tail. }
destruct Guard as(w&G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then Ys6 else Skip,after))by(exact(Yerp after YCL w Ys6 Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s Ys6 after)by(pose proof(branch_run YCL Ys6 Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(Ys6,after))as[[res|]z]eqn:Writes.
+injection Tail as<- <-;destruct Good as[Bad|(v&E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z(YcQ s z(strlit "dep"))eq_refl(Collision after z v Here Oa Empty Writes Pa))|discriminate].
+exfalso;exact(Y7l Ys6 eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v& ->)];[|exfalso;exact(Yiq creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(Yrh _ _ _ _ _ Tail)as(args&b&env&sh&value&z&A&L&B& ->).
assert(D:FLOOKUP Yh(strlit "process_create_message")=Some([(strlit "msg",One)],(Yi guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Call))D L)as ->.
set(child:=set_locals env(dec_clock after))in*.
assert(Here:reached create_branch s(Yi guestFn_process_create_message)child)by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(YET _ _ _ _ _ Tail)))]).
pose proof(YaO _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,Ya s(strlit "msg")ptr ->Ya child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:Ya after(strlit "msg")ptr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(YP _ _(proj1 M)_ _ Call)in Lookup.
destruct(QbI.Yd2 _ _ _ _ _ _ _ _ D Lookup)as(m& -> &ChildLocal&_).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z(YcQ s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep"))eq_refl(Create child z value Here B End ChildMsg(FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply YcI;[discriminate|];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.
End Creation.
Lemma Yerr {F}(s t:state 64 F)msg rv:Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->evaluate(YdG,s)=(Some(panSem.Return rv),t) ->eval s YLm=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 Yq1),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YLm)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal YZT(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZT)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIK s _ 24 v V)as(m&Ptr&Read);unfold Ya in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as<-.
rewrite Cell in Read;injection Read as<-;exact(eq_sym G).
Qed.
Theorem Yers {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):mapped s ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->evaluate(YdG,s)=(Some(panSem.Return rv),t) ->P s ->
(forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->P mid/\(r=None ->Ya mid(strlit "out")packet)) ->
(forall post,reached YdG s YkN post ->evaluate(YkN,post)=(Some(panSem.Return rv),t) ->Ya post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(Yerr s t msg rv Msg Zero Run)as Guard.
set(sel:=If YLm create_branch YJM).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 Yq1)in Whole;change(evaluate(Seq sel YkN,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl(or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached YdG s YkN mid)by(rewrite(proj2 Yq1);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl(or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live&O).
exact(Results mid At Whole(O eq_refl)Live).
Qed.
End Qb3s.
Module QSv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG Qaf Qaa Qac QU Qbr QeD Qw1 Qb38 QiI Qb3A QaA QaR Qc0 QbF QdJ QiV Qar Qr7 QtD QiG Qys QfJ Qcq Qbs Qf0 Qcm QaP Qbo Qae QJ Qaz QaD QY Qlo QiB Qsh QaK Qca QgF QZ Qbv QaV Qaj Qa4 QQ Qab Qam Qad Qdq Qb3B QiL QT Qic Qb3r Qb3s QEx QzF Q75 QbG QbD QmJ Qtl QaF2 QaX Qaus QC0.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).
Definition Yert msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in((child=Yi guestFn_account_deployable/\seed en packet stop) \/ (child=Yi guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->(child=Yi guestFn_account_deployable ->bridge mid packet stop) /\registered mid/\forall a,watch a ->memory mid a=memory en a.
Theorem Yeru msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,Yl t=Yl s ->bridge s packet stop ->bridge t packet stop) ->mapped start ->Ybh start ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yert msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdG route msg packet ->reached QG.entry_call start YdG route ->evaluate(YdG,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,QJ.entry_call route(strlit "account_deployable")YDS(Yi guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->registered route ->registered last/\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s/\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T&W);split;[exact(Ygb u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdG route create_branch route).
{ rewrite(proj2 Yq1);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yerr route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yi guestFn_account_deployable/\seed en packet stop) \/(p=Yi guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=Yi guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T(Reg&W).
destruct(Calls en mid p v packet stop Kind
ltac:(destruct Origin as(site&ls&ret&V&E&R&C&N&Hp&Path);exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ At To)))))))))
(Yn _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next&R&K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(Yers route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(Yerq route packet P Fr Mr Out(fun s=>bridge s packet stop)mid r(fun u v=>FrameBridge u v packet stop)Ev Good I _ _ _).
+intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live)as(Next&Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(Ytt _ en z _(strlit "evm_empty")
(YqU _ _ _ _ _(Yn _ _ _ _ _ _ Outer To)Empty)Ex).
+intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live)).
+intros en z v To Output E Ex((Tables&Catalog) &W).
destruct(Yero en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)as(T&C&K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output((Tables&Catalog) &W).
destruct(YeoW post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia)
(path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T&C&K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.
End Creation.
End QSv.
Module Qdz.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ Qa7 QeH Qag Qcq Qr7 Qic QiI QiB Qaz QaD QSv QcH.
Definition Ybt {F}(s:state 64 F)log:=FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Definition YbO(bs tx log bo arr:word64)floor:=w2n bs+80<=w2n log/\w2n log+YJ<=w2n bo/\w2n bo+88<=w2n arr/\
w2n arr+128<=w2n tx/\w2n arr+128<=floor.
Lemma Yerv {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:YkJ bo arr pl rows n bs(fun x=>x=ws)s ->YepB bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->Ybt s log/\YbO bs tx log bo arr floor.
Proof.
intros(_&All)(_&_&_&_&Geo&Sk&J&_).
destruct(All ws eq_refl)as(_&idxJ&_);destruct idxJ as(idx&hp&key&j&owner&tab&_&Key&Log&Cap&_&After&End&Gap&_).
rewrite Sk in Key;injection Key as<-;rewrite J in Log;injection Log as<-.
destruct Geo as[Buf[BsLo Tail]KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold YbO;repeat split;lia].
Qed.
Definition YVi(p:prog 64):=keeps_key(strlit "journal")Ydm p=true/\
keeps_key(strlit "journal_cap")Ydm p=true.
Lemma YlU {F} p(s:state 64 F)q t log:code s=Yh ->YVi p ->reached p s q t ->Ybt s log ->Ybt t log.
Proof.
intros C(J&Cap)At(Name&Limit);split.
- rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C J At));exact Name.
- rewrite(proj2(Yal _ _(proj2(proj2 journal_globals_fixed))_ _ _ _ C Cap At));exact Limit.
Qed.
Lemma Yerw {F} p(s t:state 64 F)r log:code s=Yh ->YVi p ->evaluate(p,s)=(r,t) ->Ybt s log ->Ybt t log.
Proof.
intros C(J&Cap)Ev(Name&Limit);split.
- rewrite(Yar _ _(proj2(proj1 journal_globals_fixed))(p,s)C J _ _ Ev);exact Name.
- rewrite(Yar _ _(proj2(proj2 journal_globals_fixed))(p,s)C Cap _ _ Ev);exact Limit.
Qed.
End Qdz.
Module Q9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybh s/\Ygu s ev/\YcW s bs pl rows n bo arr tx log builder msg fence first.
Import QEL QoF Qce Qys QaR Qar.
Theorem Yerx {F}(s t:state 64 F)ev rec op fuel:YwC YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=YaZ s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ya5 z ev rec/\(forall k,List.In k YQw ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold YwC in Static;destruct(YfU op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(YkY _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Ytj p en z ev rec fuel r Static M Fr(Yh7 s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(Yh7 z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YWw entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YtI entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(Yh7 u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Q9J.
Module Q9K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QEL QoF Qce Qaqz.
Lemma Yery {F}(s t:state 64 F)ev rec hp op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->Ya5 z ev rec/\(forall k,List.In k YQw ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(Yh7 z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YWw entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YtI entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(Yh7 u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n Yz)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Theorem Yerz {F}(s t:state 64 F)ev rec hp b:95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(Yery s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(Ye3R b(YaZ s(n2w b))z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Q9K.
Module Qb3t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QEL QoF Qce Qwt QadH.
Theorem Yes0 {F}(s t:state 64 F)ev rec hp r:mapped s ->YH ev ->Ya5 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YdDd,s)=(r,t) ->Yaf r ->Ya5 t ev rec/\(forall k,List.In k YQw ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr(V&C&B&Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDe,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDg s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDi s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)32/\evaluate(YdDf,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDh x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDj x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Ya5 u ev rec).
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Ytj YdDf u z ev rec 2 r calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as(St&Keys&Low).
pose proof(eq_trans End Last)as Exit;split;[exact(Yh7 z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yz)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qb3t.
Module Qb3u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QEL QoF Qce Qwt QadH Qb3t QadI QdN QYO Qbe.
Definition Yes1 {F}(origin x:state 64 F)ev rec(hp:word 64):=Ya5 x ev rec/\(forall k,List.In k YQw ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=w2n hp ->memory x a=memory origin a.
Lemma Yes2 {F}(origin x y:state 64 F)ev rec hp:Yy y=Yy x ->Yes1 origin x ev rec hp ->Yes1 origin y ev rec hp.
Proof.
intros Same(S&K&W);split;[exact(Yh7 x y ev rec Same S)|split].
- intros k InK;rewrite(f_equal snd Same:globals y=globals x);exact(K k InK).
- intros a Low;rewrite(f_equal fst Same:memory y=memory x);exact(W a Low).
Qed.
Theorem Yes3 {F}(s t:state 64 F)ev rec hp r:mapped s ->YH ev ->Yo s hp ->w2n hp<=w2n Yz ->Ya5 s ev rec ->evaluate(Yi guestFn_op_calldataload,s)=(r,t) ->YaX r ->Yes1 s t ev rec hp.
Proof.
intros M Fr Hp Hi St Run Flow;set(root:=Yi guestFn_op_calldataload)in*.
set(P:=fun x=>Yes1 s x ev rec hp).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Yes2 s x y ev rec hp E)).
assert(Join:forall x y,P x ->Yes1 x y ev rec hp ->P y).
{ intros x y(_&K&W)(Sy&Ky&Wy);exact(conj Sy(conj(fun k I=>eq_trans(Ky k I)(K k I))(fun a L=>eq_trans(Wy a L)(W a L)))). }
assert(Short:forall x y:state 64 F,Ye2d x ev rec y ->Yes1 x y ev rec hp).
{ intros x y(S&K&W);split;[exact S|split;[exact K|intros a Low;apply W;change(w2n Yz)with scratchStart in Hi;lia]]. }
refine(YdDZ root s P Move _ _ _ _ M root QadI.calldata_load_checked s r t(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+unfold ProofBatch0057.QadI.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:Yo x hp)by(unfold Yo;rewrite(proj1(proj2 L))by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(QadI.calldata_suffix_exits x z E)].
apply(Yes0 x z ev rec hp(Some o)(path_mapped _ _ _ _ M At)Fr(proj1 L)Hx Hi E);destruct o;exact Good||contradiction.
+apply Short;exact(Ytj q x z ev rec 2 out Chk(path_mapped _ _ _ _ M At)Fr(proj1 L)E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt out z At L Enter E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
refine(Yes2 s x z ev rec hp _ L). exact(YbV 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z out(proj1 Mx)E).
+refine(Yo1 root s P Move YcH _ M 2 site f args Write Here).
intros site' g argv C H' x body ls rt out z At L Enter E Good.
apply(Join x z L),Short.
exact(YDF root s x ev rec M Fr site' g argv C H' x body ls rt out z At(conj(proj1 L)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter E Good).
Qed.
End Qb3u.
Module Q9Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QG QaU Qah Qar1 Q51 QWe QMT Qce QoF Qgd Qb3u QtV Q9K Qwt Qad Qae.
Local Transparent dispatcher Yh.
Lemma Yes4:
(exists cost,YfU(n2w 53)dispatcher=Some(cost,Some(Ykj(strlit "op_calldataload")))) /\
lookup_code Yh(strlit "op_calldataload") (@nil(panSem.v 64))=Some(Yi guestFn_op_calldataload,(FEMPTY,One)).
Proof.
split;[vm_compute;eexists;reflexivity|].
unfold lookup_code;match goal with|-context[FLOOKUP Yh ?f]=>match goal with|-_=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Yes5 {F}(s t:state 64 F)ev rec hp:eval s Yaq=Some(ValWord(n2w 53)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi;apply(Yery s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r Run Good;set(en:=YaZ s(n2w 53))in*;destruct Yes4 as(Route&Look).
apply(YyT en z _ _ _(fun x=>Yes1 s x ev rec hp)r Route Look eq_refl M(fun x y=>Yes2 s x y ev rec hp));[|exact Run|exact Good].
intros t' out Body Flow;apply(Yes3(set_locals FEMPTY(dec_clock en))t' ev rec hp out M Fr Hp Hi St Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End Q9Y.
Module Quh.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ QwG Qkx Qv3 QmG Qpz Qrq QY QyS QUS.
Import asm.
Import QxF Qy7 QU QaO QjU QCO Qak QcY QhO Qac QaU QaG.
Local Abbreviation guard_body:=(Yi guestFn_require_not_static).
Definition Yes6:exp 64:=panLang.Load One(Op Add[Ygp 112;panLang.Const(n2w 144)]).
Definition Yes7 {F}(s:state 64 F)ev msg flag:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memaddrs s(ev+n2w 112)%w/\Yj s ev 112=panSem.Word msg/\
memaddrs s(msg+n2w 144)%w/\Yj s msg 144=panSem.Word flag/\flag<>n2w 0.
Lemma Yes8 {F}(s:state 64 F)ev msg flag:Yes7 s ev msg flag ->eval s Yes6=Some(ValWord flag).
Proof.
intros(Ev&D&M&Dm&Cell&NZ);pose proof(YeI s ev 112 msg Ev D M)as Read.
unfold Yes6;cbn[eval extra.OPT_MMAP];rewrite Read.
change(mem_load One(word_add msg(word_add(n2w 144)(n2w 0))) (memaddrs s)(memory s)(structs s)=Some(ValWord flag)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Ok|Bad];[unfold Yj in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma Yes9 {F}(s:state 64 F)ev msg flag:Yes7 s ev msg flag ->evaluate(guard_body,s)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 8))),empty_locals s) \/evaluate(guard_body,s)=(Some Error,s).
Proof.
intros S;pose proof(Yes8 _ _ _ _ S)as Read;destruct S as(_&_&_&_&_&NZ).
assert(G:eval s(Cmp NotEqual Yes6(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
change guard_body with(Seq(If(Cmp NotEqual Yes6(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 8)))panLang.Skip)(panLang.Return(panLang.Const(n2w 0)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(eshapes s)(strlit "EvmErr"));[destruct(_&&_)%bool|];auto.
Qed.
Definition static_check:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma Yxg(f:mlstring)(body:prog 64):FLOOKUP Yh f=Some([],(body,One)) ->lookup_code Yh f([]:list(panSem.v 64))=Some(body,(FEMPTY,One)).
Proof. unfold lookup_code;intros Fn;rewrite Fn;repeat match goal with|-context[bool_decide ?P]=>let B:=fresh in assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. Qed.
Theorem YesA {F}(s t:state 64 F)ev msg flag tail r:code s=Yh ->Yes7 s ev msg flag ->evaluate(Seq static_check tail,s)=(r,t) ->Yaf r ->r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Code Static Run Good;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn static_check)in Run;cbn[static_check evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:lookup_code Yh(strlit "require_not_static")([]:list(panSem.v 64))=Some(guard_body,(FEMPTY,One)))by(apply Yxg;vm_compute;reflexivity).
rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(Yes9(set_locals FEMPTY(dec_clock s))ev msg flag Static)as[R|R];rewrite R in Run;injection Run as<- <-;[split;reflexivity|contradiction].
Qed.
End Quh.
Module Qb3v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc QcY Qbl Qaqf QVr Qxb Qqn QaP Qce.
Lemma YesB {F}(s t:state 64 F)ev rec parent base cap dst a e r:YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->w2n base<=w2n dst ->w2n dst+32<=w2n base+32*w2n cap ->eval s a=Some(ValWord dst) ->(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->YKD s ev rec parent ->evaluate(panLang.Store a e,s)=(r,t) ->YKD t ev rec parent/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word cap.
Proof.
intros Fr Fp Gap Above Ptr Cap Lo Hi A Width((Ev&C&Empty&Stack) &Bank&P)E.
destruct Stack as(b&h&c&fp&top&B&H&K&Size&Limit&Floor&Fit&T&FpKey&FL&FT&Top).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-.
destruct Bank as(b' &c' &top' &B&K&T' &Below&Apart).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-;rewrite T in T';injection T' as<-.
destruct(YLG a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
assert(Header:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia));auto].
split;[|split].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
exists base,h,cap,fp,top;rewrite(Header 8 ltac:(lia)),(Header 16 ltac:(lia)),(Header 232 ltac:(lia)),Gl;repeat split;try assumption;lia.
- exists base,cap,top;rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia)),Gl;auto 7.
- apply(holds_local _(memory s)(memory t));[|exact P];intros addr In.
pose proof(Ye0q parent ev rec addr Fp Gap Above In);apply Keep;unfold YlI;lia.
Qed.
Lemma YesC {F}(s t:state 64 F)ev rec parent i j sp rv:mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YKD s ev rec parent ->evaluate(Yi guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YKD t ev rec parent.
Proof.
intros M Fr Fp Rec Above I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya9(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeI s ev k v Ev);[apply(Ycg s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ya9(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ya9(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya9(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdCX(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdCZ s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdCY base sp i);set(pb:=YdCY base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdCX(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdCZ s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRk _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRk _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcO _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcO _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCa base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdCa base sp j cap ev Gap Size Lj)as(LoB&HiB).
assert(Bound:forall k,w2n k<w2n sp ->w2n(YdCY base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YdCY;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct(YesB s6 u ev rec parent base cap pa _ _ None Fr Fp Rec Above Ptr Cap LoA(Bound i Li)A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB)Live WriteA)as(Lu&Pu&Cu).
destruct(Ybl _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YesB u z ev rec parent base cap pb _ _ None Fr Fp Rec Above Pu Cu LoB(Bound j Lj)B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;exact Lz|discriminate End].
Qed.
End Qb3v.
Module Qb3w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qag Qce Qaqf QHE Qaqg QGX Qzq QcW QbZ.
Lemma YesD {F}(s t:state 64 F)ev rec parent hp nbytes r:mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YKD s ev rec parent ->evaluate(Yi guestFn_op_push,s)=(r,t) ->Yaf r ->YKD t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVC s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPM,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ye0u(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(Ye0u(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhL s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yar _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(Ye1V u t ev rec parent hp nbytes r(YQ _ _ _ _ E M)Fr Fp Low Gap Above(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem YesE {F} b(s t:state 64 F)ev rec parent hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->YKD s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->YKD t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(YbtK b Range)as L.
unfold routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yi guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtN b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtg b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
apply(Ye1R u t ev rec parent End);exact(YesD en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem YesF {F}(s t:state 64 F)ev rec parent hp b:YdCk b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->YKD s ev rec parent ->evaluate(YA,s)=(None,t) ->YKD t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(Ye1T s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
set(en:=YaZ s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YKD z ev rec parent).
{ intros z r Run Good;exact(YesE b en z ev rec parent hp r(conj A B)eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ye1R u t ev rec parent(f_equal(@Yy _)End)).
exact(Ye1S entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qb3w.
Module Qb3x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc Qkx QqJ Qei QGX QaZ QcY Qbl.
Import asm.
Import lemmas.
Import QadA QDl Qpi QajO QQV QGF Qaqf QHE Qb3v Qb3w QcW QbZ Qzq Qtm Quh.
Definition YesG:list N:=[85;93;240;245;255].
Definition YesH(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma YesI b:List.In b YesG ->exists f tail,QQV.routed_leaf b=Some(YesH f) /\
lookup_code Yh f([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with| |- context[QQV.routed_leaf 85]=>exists(strlit "op_sstore")
| |- context[QQV.routed_leaf 93]=>exists(strlit "op_tstore")
| |- context[QQV.routed_leaf 240]=>exists(strlit "op_create")
| |- context[QQV.routed_leaf 245]=>exists(strlit "op_create2")
| |- context[QQV.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply Yxg;vm_compute;reflexivity].
Qed.
Theorem YesJ {F} b(s t:state 64 F)ev msg flag r:List.In b YesG ->Ya s(strlit "op")(n2w b) ->code s=Yh ->Yes7 s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Byte Op Code Static Run Good;destruct(YesI b Byte)as(fn&tail&L&Fn).
unfold QQV.routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s Op)as(_&Path&_);rewrite Path in Run.
unfold YesH in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in*.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as<- <-;contradiction].
- destruct(YesA en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as<- <-;destruct(YesA en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
Qed.
End Qb3x.
Module Qb3y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import asm.
Import panLang.
Import Qak QaL QmY Qyi Qba Qde Qpq QZ QaG QhU Qat QaE Qcg QbZ QcW.
Import lemmas.
Import Qbc QpY QaO QbJ QaC QcS QRU Quh.
Local Opaque Yh evaluate dispatcher.
Lemma YesK f args tail params b sh:FLOOKUP Yh f=Some(params,(b,sh)) ->YdAZ b ->YdAZ(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I||reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Lemma YesL k sh e tail:YdAZ tail ->YdAZ(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I||reflexivity].
lazymatch goal with|-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.
Definition YesM(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma YesN {F}(s t:state 64 F)r:code s=Yh ->evaluate(static_check,s)=(r,t) ->Yl t=Yl s/\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@YCt F _(fun x:state 64 F=>x)YesM _ static_check ltac:(vm_compute;reflexivity)s t r C Run).
Unshelve.
intros f H;unfold YesM in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP Yh(strlit "require_not_static")=Some([],(Yi guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exact(@YCt F _(fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H) (Yi guestFn_require_not_static)eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.
Lemma YesO tail:YdAZ tail ->YdAZ(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(YesN s u r C Guard)as(Same&Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _(Bad _ eq_refl))].
- assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(Ya9(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yl u)(Ya9(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.
Fixpoint rejection_check(fuel:nat)(p:prog 64):bool:=if YdAb p then true else match fuel with O=>false|S d=>match p with|Dec _ _ _ tail=>rejection_check d tail|Seq(Call(Some(None,None))f args)tail=>if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)then rejection_check d tail
else match FLOOKUP Yh f with Some(_,(b,_))=>rejection_check d b|None=>false end|_=>false end end.
Local Opaque YdAb YdAZ.
Lemma YesP fuel p:rejection_check fuel p=true ->YdAZ p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if YdAb p then true else false)=true ->YdAZ p).
destruct(YdAb p)eqn:First;[intros _;exact(YdAc p First)|discriminate].
- cbn[rejection_check];destruct(YdAb p)eqn:First;[intros _;exact(YdAc p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply YesL;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _*option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _&&_)%bool eqn:G.
+apply andb_true_iff in G as(Name&Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply YesO;now apply IH|discriminate Args].
+destruct(FLOOKUP Yh _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(YesK _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.
Definition YesQ(op:word 64):=match YfU op dispatcher with|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma YesR {F}(s t:state 64 F)op r:YesQ op=true ->Ya s(strlit "op")op ->code s=Yh ->eval s(Ya9(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yl t=Yl s.
Proof.
intros Check Arg C Zero Run;unfold YesQ in Check;destruct(YfU op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(YkY _ _ _ R s Arg)as(_&Eq&_);rewrite Eq in Run.
pose proof(YesP 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End Qb3y.
Module Qb3z.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qbe Qas QdV QYO QnW QakM Qyh.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yee x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:mapped start ->YH ev ->forall site f args,YcH f=true ->YN site f args ->YcF root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YBf f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAi x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAh(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAg(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdgE x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdgF(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdgG(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Lemma YesS(leaf:prog 64->bool)fuel:mapped start ->YH ev ->
(forall p,leaf p=true ->Yd0 root start P p) ->forall p,YeN(fun q=>leaf q||Yeh(effect_function YcH fuel)q)
(YEP(effect_function YcH fuel))p=true ->Yd0 root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdgH x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(YdDZ root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(YqR q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbV 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(Yo1 root start P T YcH(indexed_stack_writer M Fr)M fuel site f args Write Here).
Qed.
End Regions.
End Qb3z.
Module Qb40.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qbe Qas QdV QYO QnW QakM Qyh QP7 QpY Qa8 Qxd QdZ Qb3z Qkx QqJ QRZ Qk9 QhN Qfq.
Lemma YesT {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:YrO f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->Yee z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YrO in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Ix).
set(cont:=set_var(strlit "masked")v(set_locals(locals s)z)).
assert(At:YxF s cont(strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(YZZ s cont(strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(YwL(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qb40.
Module QGd.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qas QdV QYO QnW QakM Qyh QP7 QpY Qa8 Qxd QdZ Qb3z Qb40 Qbe QI0.
Fixpoint leading_pops(p:prog 64):N:=match p with DecCall _ _ f _ q=>match YrO f with Some cost=>cost+leading_pops q|None=>0 end|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0|Dec _ _ _ q=>leading_pops q|_=>0 end.
Lemma YesU {F}(s:state 64 F)ev:Ygu s ev ->YcMJ s ev.
Proof. intros(base&h&cap&fp&top&_&H&C&Le&Sz&_);unfold YcMJ,Ybj;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P(s:state 64 F):=Yee s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma YesV p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybj s ev 16<leading_pops p ->evaluate(p,s)=(r,t) ->Yaf r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybj st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;pose proof(IHp en last o M Fr(YjZ st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Tail Flow)as Out;match goal with|- P ?dst=>exact(YjZ last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,st))as[o u]eqn:A in E;pose proof(Ydq _(YbV 3)a R st u o(proj1 M)A)as Same;pose proof(YQ _ _ _ _ A M)as Mu;pose proof(YdgH st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A)Live)as Lu;assert(H:Ybj u ev 16=Ybj st ev 16)by(unfold Ybj,Yj;now rewrite(f_equal fst Same:memory u=memory st));destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YrO m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yaf o ->P u).
{ exact(YesT site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:YxF st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMN st cont m m0 l ev cost Price M Fr(proj1(proj1 Live)) (YesU st ev(proj2(proj2(proj2(proj1 Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(YjZ u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YQ _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(YjZ last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(YjZ u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Flow))end.
Qed.
End Prefix.
End QGd.
Module Qb41.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs QnW Qk9.
Lemma YesW {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width((V&C&B&Stack) &G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YLG a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YSu s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
Qed.
End Qb41.
Module Qb42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs QadD QadE QadF QdN QVq Qbw Qax QaAB QbU.
Definition jump_body(conditional:bool):prog 64:=Yi(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>match frame_offset addr with Some w=>bool_decide(w=n2w 0) &&bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydx(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaG jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:YeN(fun q=>jump_dest_write q||Yeh(effect_function YcH 2)q)(YEP(effect_function YcH 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(Yfs(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with|-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with|-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W&D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _|- _=>unfold frame_offset in A;repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import QnW Qb41 Qb3z.
Theorem YesX {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(YesS _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YesW x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr(YdC x _ ev 0 Ev)_ Live E).
exact(YdDX jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qb42.
Module Qb43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ QgT Qbd QNG QiS Qoy Qa9 Qcm QeI Q1J QaI Qfq QgB QajJ Qby Qajt QacD QakL QdE Qbh Qdv.
Lemma YesY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yo s hp ->Yo t hp ->Yet s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P((Rt&Cache&Idx) &Handles)Keys D B Keep.
pose proof Rt as(h&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
unfold Yo in H;rewrite Pin in H;injection H as<-.
split;[split;[apply(YVH s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YdgD s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j Off;unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
End Qb43.
Module Qb44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM.
Import QdV QdE Qbh Qrb QaI QhF Qb5 Qwt.
Example calldata_end_checked:Yeh(effect_function YcH 2)YdDf=true.
Proof. vm_compute;reflexivity. Qed.
Import QnW Qb43 Qfq.
Theorem YesZ {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YdDd,s)=(r,t) ->Yaf r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V&C&B&Stack) &Ix).
pose proof Ix as((G&_) &_).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDe,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDg s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDi s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)32/\evaluate(YdDf,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDh x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDj x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Yee u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(YesY s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold Yo;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(YqR YdDf u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdgH z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qb44.
Module Qb45.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM.
Import QdV QdE Qbh Qrb QaI QhF Qb5 Qwt Qa0 QadG QadF QadH QRn QdN Ql8.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=YdDd)then true else false.
Local Definition data_leaf p:=chosen_calldata p||Yeh(effect_function YcH 2)p.
Local Definition data_call:=YEP(effect_function YcH 2).
Lemma calldata_load_checked:YeN data_leaf data_call(Yi guestFn_op_calldataload)=true.
Proof.
cbn[Yi guestFn_op_calldataload body];apply YdDl;[vm_compute;reflexivity|apply YdDm].
- apply YdDk;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YdDn,YdDl;[vm_compute;reflexivity|].
change(YeN data_leaf data_call YdDd=true);apply YdDk;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdDd,s)<>(None,t).
Proof.
intro E;unfold YdDd in E;cbn[Yi guestFn_op_calldataload body]in E.
destruct(YbUJ _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUJ _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya3 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUJ _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yaox p eq_refl u z3 E4)end.
Qed.
Import QnW Qb44 Qb3z.
Theorem Yesa {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_op_calldataload,s)=(r,t) ->YaX r ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=Yi guestFn_op_calldataload)in*.
refine(YesS prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YesZ x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good||contradiction.
Qed.
End Qb45.
Module Qb46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce Qgd Q9c Qsk QEh Q51 QadI QadJ QHQ Qtm QadK Qb42 Qb45 Qar2 QakU QVH QnW.
Theorem Yesb {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:YdDu b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YA,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(Ydgb s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(YdgY s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaZ s(n2w b))in*.
pose proof(YjZ s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold YdDt in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(Ye3s en z(n2w 53)(strlit "op_calldataload")(Yi guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Yesa entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjZ en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye3s en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YesX false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjZ en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye3s en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YesX true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjZ en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb46.
Module QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce Qgd Q9c Qsk QEh Q51 QadI QadJ QHQ Qtm QadK Qb42 Qb45 Qar2 QakU QVH QnW Qb46 Qaqr Qaqx QGd Qa8.
Definition Yesc(p:prog 64):option(mlstring*list(exp 64)):=match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args)else None|_=>None end.
Lemma Yesd p f args:Yesc p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[Yesc];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with|-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate]end|match goal with|-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition Yese(p:prog 64):N:=match Yesc p with Some(f,_)=>match FLOOKUP Yh f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma Yesf {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:Ybj en ev 16<Yese p ->mapped en ->YH ev ->Yee en ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,en)=(r,z) ->Yaf r ->Yee z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold Yese in Short;destruct(Yesc p)as[[f args]|]eqn:Shape;[apply Yesd in Shape;subst p|lia].
destruct(FLOOKUP Yh f)as[[params[p sh]]|]eqn:Fn;[|lia].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yh)by exact(proj1 M);pose proof(Yaj _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->Yee u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(YesV ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YjZ en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YjZ u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YjZ u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count(p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>Yese p end.
Lemma Yesg {F}p:forall(en z:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first,Ybj en ev 16<nested_operand_count p ->mapped en ->YH ev ->Yee en ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,en)=(r,z) ->Yaf r ->Yee z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;try solve[eapply Yesf;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr(YjZ en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Tail Good)as Out.
eapply(YjZ u);[reflexivity|exact Out].
Qed.
Definition Yt1(op:word 64):N:=match YfU op dispatcher with Some(_,Some leaf)=>match Yesc leaf with Some(f,_)=>match FLOOKUP Yh f with|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem Yesh {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:Ybj s ev 16<Yt1 op ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YA,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold Yt1 in Short.
destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(Yesc leaf)as[[f args]|]eqn:Name;[apply Yesd in Name;subst leaf|lia].
destruct(FLOOKUP Yh f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(YdgY s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=YaZ s op)in*.
destruct(YkY _ _ _ Route en eq_refl)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yh)by exact(proj1 M);pose proof(Yaj _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->Yee u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases(Ybj s ev 16)(leading_pops p))as[Direct|Rest].
- exact(YesV ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YjZ s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Direct Body).
- assert(Forward:Ybj s ev 16<nested_operand_count p)by lia;exact(Yesg p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr(YjZ s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YjZ u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YjZ u);[reflexivity|exact(Kept Good)].
Qed.
End QoG.
Module Qb47.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QGd QoG Qce QP7 QpY Qa8 QQ QG Qac Qbe Qah QJ Qaf QT QN Qaa QZ Qap QaU Qbk Qsk QaJ Qam Qei QdZ Qxd Qao QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya5 s ev rec.
Hypothesis Data:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,YrO f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,P s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Local Lemma Same(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yy F)E)). Qed.
Lemma Yesi p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybj s ev 16<leading_pops p ->evaluate(p,s)=(r,t) ->Yaf r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybj st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;pose proof(IHp en last o M Fr(Same st en eq_refl Live)Short Tail Flow)as Out;match goal with|- P ?dst=>exact(Same last dst eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,st))as[o u]eqn:A in E;pose proof(Ydq _(YbV 3)a R st u o(proj1 M)A)as Eq;pose proof(YQ _ _ _ _ A M)as Mu;pose proof(Data st u Eq Live)as Lu;assert(H:Ybj u ev 16=Ybj st ev 16)by(unfold Ybj,Yj;now rewrite(f_equal fst Eq:memory u=memory st));destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YrO m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yaf o ->P u).
{ exact(Calls site st m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:YxF st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMN st cont m m0 l ev cost Price M Fr(proj1(Stack st Live)) (YesU st ev(proj2(proj2(proj2(Stack st Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YQ _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl(Kept Flow))end.
Qed.
Lemma Yesj(en z:state 64 F)p r:Ybj en ev 16<Yese p ->mapped en ->YH ev ->P en ->evaluate(p,en)=(r,z) ->Yaf r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold Yese in Short;destruct(Yesc p)as[[f args]|]eqn:Shape;[apply Yesd in Shape;subst p|lia].
destruct(FLOOKUP Yh f)as[[params[p sh]]|]eqn:Fn;[|lia].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yh)by exact(proj1 M);pose proof(Yaj _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->P u)by(exact(Yesi p entry u _ M Fr(Same en entry eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma Yesk p:forall(en z:state 64 F)r,Ybj en ev 16<nested_operand_count p ->mapped en ->YH ev ->P en ->evaluate(p,en)=(r,z) ->Yaf r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;try solve[eapply Yesj;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u o Short M Fr(Same en entry eq_refl Live)Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem Yesl(s t:state 64 F)op r:Ybj s ev 16<Yt1 op ->Ya s(strlit "op")op ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold Yt1 in Short.
destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(Yesc leaf)as[[f args]|]eqn:Name;[apply Yesd in Name;subst leaf|lia].
destruct(FLOOKUP Yh f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(YkY _ _ _ Route s Op)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code s=Yh)by exact(proj1 M);pose proof(Yaj _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->P u).
{ destruct(N.lt_ge_cases(Ybj s ev 16)(leading_pops p))as[Direct|Rest].
- exact(Yesi p entry u _ M Fr(Same s entry eq_refl Live)Direct Body).
- assert(Forward:Ybj s ev 16<nested_operand_count p)by lia;exact(Yesk p entry u _ Forward M Fr(Same s entry eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End Qb47.
Module QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qbe Qas QdV QYO QnW QakM Qyh QP7 QpY Qa8 Qxd QdZ Qb3z Qkx QqJ QRZ Qk9 QhN Qfq Qb47 QEL QWe QMT QoF QoG QkP.
Lemma Yesm {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:YrO f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,YQi origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->YQi origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YrO in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(YDF site s origin ev rec M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Keys&Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(YwL(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
Definition Yrz {F}(s:state 64 F)(op:word 8):=exists ev,YF s ev/\Ybj s ev 16<Yt1(w2w op).
Theorem Yesn {F}(s t:state 64 F)ev rec(op:word 8):Yrz s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other&Active&Short)Fetch M Fr Low Gap St.
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
apply(Ye3k s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaZ s(w2w op))in*.
refine(Yesl ev rec(fun x=>YQi s x ev rec) (fun x H=>proj1 H)
(fun x y=>Ye3d s x y ev rec)_ en z(w2w op)r Short eq_refl M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
intros site x;exact(Yesm s site x ev rec).
Qed.
End QiR.
Module Qb48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce Qgd Q9c Qsk QEh Q51 QadI QadJ QHQ Qtm QadK Qb42 Qb45 Qar2 QakU QVH QnW Qb46 Qaqr Qaqx.
Definition Yeso b:=((b=?231)||(b=?232))||YdDt b.
Theorem Yesp {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:Yeso b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YA,s)=(None,t) ->Yee t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(Yesb s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold YdDu;now rewrite Old)Fetch M Fr Low Gap Live Call)].
apply(YdgY s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaZ s(n2w b))in*.
pose proof(YjZ s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(Ye3s en z(n2w 231)(strlit "op_swapn")(Yi guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye30 entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjZ en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye3s en z(n2w 232)(strlit "op_exchange")(Yi guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye3O entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjZ en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb48.
Module Qb49.
Import Base.
Import words.
Import QoG Qb48 Qtm Qbk.
Open Scope N_scope.
 
Definition check_operands:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition Yesq(b:N):bool:=if List.existsb(Nat.eqb(N.to_nat b))check_operands then(0<? Yt1(n2w b)) ||Yeso b|| (b=?71) || (b=?74)else Yeso b||YdDU b.
Example empty_operand_alphabet:forallb(fun i=>Yesq(N.of_nat i))YzK=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yesr(b:word 8):Yt1(w2w b)=0 ->Yeso(w2n b)=false ->YdDU(w2n b)=false ->w2n b=71 \/w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold Yesq in All;change(Yt1(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _)in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold YzK;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb49.
Module Qcr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import Qce QoF Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QCx.
Definition Ycl {F}(s:state 64 F):=exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya5 s ev rec.
Definition Yess(op:word 8):=YwC YcH 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=YFy conditional) \/exists exchange,w2n op=YKO exchange.
Import QRU Qak QWe Quh Qb3x Qb3y.
Definition YrK {F}(s:state 64 F)(op:word 8):=
(YesQ(w2w op)=true/\eval s(Ya9(strlit "ev")16)=Some(ValWord(n2w 0))) \/
(List.In(w2n op)YesG/\exists owner msg flag,Yes7 s owner msg flag).
Import QiR.
Definition YeK {F}(s:state 64 F)(op:word 8):=Yess op \/YrK s op \/Yrz s op.
Import Qb49 Qb48 QoG Qtm Qzq QadK Qa8.
Theorem Yest {F}(s:state 64 F)(op:word 8)ev:
~YeK s op ->YF s ev ->Yt1(w2w op)<=Ybj s ev 16/\
(Ybj s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:Yt1(w2w op)<=Ybj s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:Yt1(w2w op)=0)by lia.
destruct(Yeso(w2n op))eqn:E.
- unfold Yeso,YdDt in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold Yess.
destruct E as[[A|A]|[[A|A]|A]].
+right;right;right;right;right;exists false;exact A.
+right;right;right;right;right;exists true;exact A.
+right;right;right;left;exact A.
+right;right;right;right;left;exists false;exact A.
+right;right;right;right;left;exists true;exact A.
- destruct(YdDU(w2n op))eqn:S.
+exfalso;apply No;left;unfold YdDU,YdCk in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold Yess;tauto.
+destruct(Yesr op P E S)as[A|A];cbn;auto.
Qed.
Lemma Yesu {F}(s t:state 64 F)ev rec(op:word 8):YrK s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(Ye3k s t ev rec(w2w op)Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:Yl z=Yl s).
{ destruct Check as[(Pop&Zero)|(Byte&owner&msg&flag&Static)].
- exact(YesR(YaZ s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YesJ(w2n op)(YaZ s(w2w op))z owner msg flag r Byte eq_refl(proj1 M)Static Run Good)). }
apply(Ye3d s s z ev rec);[exact(f_equal(@Yy F)Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.
Theorem YFI {F}(a out:state 64 F)ev rec hp(op:word 8):YeK a op ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 a ev rec ->Yo a hp ->w2n hp<=w2n Yz ->evaluate(YA,a)=(None,out) ->Ya5 out ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\
forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional&Byte)|(exchange&Byte)]]]]]|[Early|Short]].
- destruct(Yerx a out ev rec(w2w op)3 Static Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- exact(Yerz a out ev rec hp(w2n op)Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(Ye3l a out ev rec(w2n op)Range Fetch Ma
Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(Yes5 a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye3r conditional a out ev rec Fetch Ma
Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye3y exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- destruct(Yesu a out ev rec op Early Fetch Ma
Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- destruct(Yesn a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
Qed.
Theorem Yesv {F}(s t:state 64 F)rv lower(G:state 64 F->Prop):let L:=fun u=>G u/\Ycl u in
mapped s ->L s ->(forall x y,Yl y=Yl x ->G x ->G y) ->
(forall x,G x ->exists hp,Yo x hp/\w2n hp<=w2n Yz) ->
(forall x y hp,reached driver s YA x ->evaluate(YA,x)=(None,y) ->Yo x hp ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->L b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y)ev rec);now rewrite E]]]]. }
apply(YdCS L G s t rv lower Lf Gf Start(proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(YbMV driver s x y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- destruct(Finish _ _ Site Done End Time(Lf _ _ Frame Before))as(R& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+intro On;destruct(YeL _ On)as(w&Guard&Pos&_).
pose proof(YcI x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybk(Ya0 x)pc)in*.
pose proof(Lf x a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(YeK a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St). destruct(Heap a Ga)as(hp&H&Max).
assert(Lift:Ya5 out ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YFI a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S&K&W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qcr.
Module Q5R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yesw(s t:state 64 F):=reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Lemma Yesx(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Yo9,s)=(None,t) ->Yesw s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Yo9=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yar k(fun _=>false)_(Yo9,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YOc _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition Yesy(s:state 64 F)lower:=
(forall ep,evaluate(QdY.epilogue_call,s)=(None,ep) ->eval s(Ya9(strlit "ev")160)<>Some(ValWord(n2w 0)) ->
~(exists w,eval s(Ya9(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->lower<=clock ep ->Yesw s ep) /\
(forall en res z,reached Ybu s Qcv.finish_body en ->Yaf res ->evaluate(Qcv.finish_body,en)=(res,z) ->lower<=clock z ->Yesw en z) /\
(forall h last exn,reached Ybu s YwS h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->evaluate(YwS,h)=(None,last) ->lower<=clock last ->Yesw h last).
Theorem Yesz(s t:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybu,s)=(None,t) ->lower<=clock t ->Yesy s lower ->Yesw s t.
Proof.
intros M Owned Room Done Exec Cut(Rollback&Finish&Catch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,Yesw x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached Ybu s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(YaO _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s Yzc=Some(ValWord(n2w 1)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybu s YGY s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If Yzc YGY panLang.Skip)s YGY s);exact(branch_run _ _ _ _ _ On). }
change(evaluate(If Yzc YGY panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(Ya3 _ _ _ _ Run)as(x&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya3 _ _ _ _ Rest)as(ep&Epi&Choice).
assert(E:G ep).
{ destruct(classic(eval s(Ya9(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep(YdE2 s ep C Clean Epi)L).
- destruct(classic(exists w,eval s(Ya9(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w&Snap&Count)|Changes].
+exact(Transfer s ep(YdEH s ep w C Snap Count Epi)L).
+apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached Ybu s YUY ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold YUY in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep YkZ)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run YkZ Yo9 YfN ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(Yesx ep t(path_mapped _ _ _ _ M Path)Owned Room Choice)E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(YbMR _ _ _ _ _ _ _ _ Arm Choice)as(v&u& [= <-] &Invoke&Body& ->).
destruct(YdE1 _ _ _ _(YP _ _ C _ _ Invoke)Invoke Body)as(en&Here&Entry& [(rv&z&Ret&Exit)|(exn&z&Throw&h&last&Caught&H&Err&Hand&End)]).
+apply(Transfer z(YcQ ep u(strlit "err2"))Exit).
exact(Pass en z(Finish en(Some(panSem.Return rv))z Here Logic.I Ret(Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+apply(Transfer last(YcQ ep u(strlit "err2"))End).
apply(Pass h last(Catch h last exn Caught Err Hand(Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en(Some(Exception(strlit "EvmErr")exn))z Here eq_refl Throw(Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Q5R.
Module Qb4A.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK QaW Qa3 QaR Qn0 QkS Qj7 QiG Qayc Qd6 QRu Qaxm Qjs QdW Qdc Qd8.
Theorem Yet0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:mapped s ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YGt s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcM s hp dir parts records zones ->Ywb dir records zones floor ->forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->w2n arr+128<=w2n(Yx ix) ->forall b len,YZ ix b len ->forall a,YB b len a ->memory t a=memory s a) ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway)
(Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybd s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }
pose proof(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact(YkI s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeOE s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Cold;right;left.
unfold YB;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(YeOE s t hp top index Ready Grow Dom Byte(fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem Yet1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:mapped s ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YGt s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcM s hp dir parts records zones ->forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->forall a,YB b len a ->memory t a=memory s a) ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(Yet0 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm
M Cat L Keep Stop Grow Accounts Key Dom Byte(fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem Yet2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:mapped s ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YGt s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcM s hp dir parts records zones ->forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->forall a,YB b len a ->memory t a=memory s a) ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(Yet1 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Pieces Ix).
unfold Yo;rewrite Keys;exact(proj1 Layout).
Qed.
End Qb4A.
Module Qb4B.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb4A QcN QRu Qayc QaI Qbh QaR Qdh Qev QdW Qae QbA Qas QiI QbP Qad QQ Qd6 QaP Qaq Qa9 Qbq Qbs Qbd QaW QaA QY Qap Qcq QN.
Open Scope N_scope.
Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:=
(List.Forall2(YaR s bs)(block_rows++[YaF])os/\
List.Forall2(YaR s tx)tx_rows fs/\List.Forall2(YaR s msg)message_access_rows warm).
Definition Yet3(a:word 64):=
(exists os fs warm,bound os fs warm/\w2n bs+80<=w2n hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\Yc1 s hp owns((os++fs)++warm) /\
Yh8 bs tx msg((os++fs)++warm)a) \/
(exists parts records zones b len,YcM s hp dir parts records zones/\
Yen s hp dir parts records zones b len/\YB b len a) \/
(exists ix b len,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) /\
YaB s hp ix/\YZ ix b len/\YB b len a).
Lemma Yet4 a:Yet3 a ->w2n a+8<=w2n hp.
Proof.
intros[(os&fs&ws&_&B&T&H&Group&Cell)|[(ps&rs&zs&b&len&D&P&C)|(ix&b&len&Name&R&S&C)]].
- destruct Cell as[C|[C|[C|(r&b&len&In&S&C)]]];unfold YB in C;try lia.
destruct(proj1 Group r In)as((Low&_&Str&Ready) &_).
pose proof(Ycw _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(Ynk _ _ _ _ _ _ D b len P);unfold YB in C;lia.
- pose proof(Yde s hp ix b len R S);unfold YB in C;lia.
Qed.
Theorem Yet5(t:state 64 F)pl rows n bo arr log buf ws floor packet bytes top:mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yet3 a ->memory t a=memory s a) ->Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Group&Catalog)Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h&os&fs&warm&L).
assert(H:Yo s h)by exact(proj1 L).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
change(YGt s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
assert(W:forall os fs warm,bound os fs warm ->Yc1 s hp owns((os++fs)++warm) ->forall a,Yh8 bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat(split;[lia|]);exact(conj G C). }
split.
- destruct(Yzp s bs tx msg fence first hp owns Group H)as(os' &fs' &w' &B&T&A&Gr' &Recover).
exact(Recover t top Stop Al Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(W _ _ _(conj B(conj T A))Gr')).
- refine(Yet1 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm
M Catalog L _ Stop(proj1 Grow) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[B|[T|[Msg|(r&b&len&In&S&C)]]];apply(W _ _ _(conj Block(conj Tx Warm))Gr);unfold Yh8;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qb4B.
Module QqS.
Import QcK Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 Qaq Qbq QcK QaI QaA Qbh QgJ Qaz Qbb Qk2.
Lemma Yki bs pl rows n bo arr tx log builder msg_fence first:YS bs pl rows n bo arr tx log builder msg_fence first(n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma Yet6 {F}(s:state 64 F)hp r(bs:word 64)base len:Ybd s hp r ->YZ r base len ->YV(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base&Width&Wide&Rep)Seg Sep.
destruct(Ycw s hp _ _ _ _ Rep Base Wide base len Seg)as(Low&Pos&_).
unfold YV in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma Yet7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->Yao t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkI s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(Yki bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(Yet6 s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End QqS.
Module Qb4C.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb4A Qb4B QcN QqS QRu Qdc Qd6 Qayc Qa3 QaP QmQ Qd8 Qdh QiG Qjs QQ Qad Qrn QiL QaR Qbd Qae Qbs Qac Qap Qa9 QdW QbA Qbh QbP QaI Qaq.
Open Scope N_scope.
Theorem Yet8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n Yz ->memory t a=memory s a) ->Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(G&Cat)Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp&old&fresh&warm&L).
change(YGt s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,Yc1 s hp owns items ->forall a,Yh8 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YB in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yet6 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base&_&Str&Live).
pose proof(Ycw s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:Y7 s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(Yzp s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yet0 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs D Floors b len Piece a C.
pose proof(Ynk _ _ _ _ _ _ D b len Piece);destruct D as(_&_&_&_&_&Lists).
pose proof(Yu2 s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold YB in C;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Yde s hp ix b len Ready Seg).
apply Words;unfold YB in C;lia.
Qed.
End Qb4C.
Module Qb4D.
Import Base.
Import words.
Import string.
Import mlstring.
Import Qei QeF.
Open Scope N_scope.
Definition blob_effect f:=YcH f||bool_decide(f=strlit "calculate_blob_gas_price").
Example Yet9:YwC blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb4D.
Module Qo3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ QwG Qa9a.
Fixpoint primitive_evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>primitive_evm_error_free allow a&&primitive_evm_error_free allow b|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f|panLang.Call _ _ _=>false|DecCall _ _ f _ q=>allow f&&primitive_evm_error_free allow q|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true|_=>nonthrowing_loop_code p end.
Lemma Ykm {F} allow: (forall f,allow f=true ->@Y9w F f) ->forall p,primitive_evm_error_free allow p=true ->@YDO F p.
Proof.
intros Env p;induction p;intro B;cbn[primitive_evm_error_free]in B.
all:try solve[intros s t err C;exact(YbNb(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply YbNe;auto|apply YbNg;auto|apply YbNl|apply YbNm].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNd;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNf;auto].
all:try solve[apply YbNk;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNh;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YbNi;auto|apply YbNj;auto].
Qed.
Fixpoint primitive_evm_safe_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yh name with|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma YjV {F} fuel name:primitive_evm_safe_callee fuel name=true ->@Y9w F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[primitive_evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yh name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(Ykm _(fun f=>IH f)b H).
Qed.
Import QuX.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)YrI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YetA {F}:@YDO F YrI.
Proof. exact(Ykm _(YjV 11)_ blob_cannot_raise_evm). Qed.
End Qo3.
Module Qil.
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
Open Scope N_scope.
Import Parameters.
Import Qam QU QJ QT QN QaC QQ Qac QCS QXX QyC Qdr Qbk QaJ FrameIterationWork Qf1 QzX Qaa QdL QbZ.
Local Opaque evaluate Yh.
Lemma YetB {F} root(start s z:state 64 F)op ret:op=244 \/op=250 ->code s=Yh ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yi(YaA op))en/\
Yl en=Yl s/\evaluate(Yi(YaA op),en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf(YY2 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YFM _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkY _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yqx _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yh(YY2 op)=Some([], (Yi(YaA op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(YY2 op)[](Yi(YaA op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YetC {F} kind f args(s t:state 64 F) :evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma YiN {F} root(start s t:state 64 F)op:code s=Yh ->reached root start YA s ->eval s Yaq=Some(ValWord op) ->evaluate(YA,s)=(None,t) ->reached root start dispatcher(YaZ s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP Yh(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY|+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(YetC _ _ _ s t E). }
assert(Enter:QJ.entry_call s(strlit "op_dispatch")[Yaq]dispatcher(FEMPTY|+ (strlit "op",ValWord op))One).
{ exists[ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End Qil.
Module Qb4E.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QuX Qxk QdK QjC QdD QhQ QQ QG QN QT Qaj Qav QJ Qae Qad.
Import Parameters.
Import QMT QEL QWe Qe0 QeF Qei QoF Qb4D Qka QdZ Qce Qa2 Qo3 Qil QY Qap QZ Qbl Qbu Qab Qaa Qac Qah Qak Qat Qam QU Qag ProtectedGlobal QaF QaJ FrameIterationWork Qaf QaU Qbk Qas QbZ QaO Qbw Qcf Qao.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher.
Definition YetD {F}(initial:state 64 F)lo:=forall en t rv,reached QG.entry_call initial YrI en ->evaluate(YrI,en)=(Some(panSem.Return rv),t) ->forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)YrI)
(YQw++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YetE {F}(initial s t:state 64 F)ev rec lo:mapped initial ->reached QG.entry_call initial YA s ->YetD initial lo ->lo<=scratchStart ->eval s Yaq=Some(ValWord(n2w 74)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye3j s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiN _ initial s t(n2w 74)(proj1 Ms)Site Fetch Call)as At.
set(P:=fun x=>Ye3h s x ev rec lo).
intros z r Run Good.
refine(YdAM QG.entry_call initial P(fun x y D _ _=>Ye3i s x y ev rec lo D)blob_effect _ M 3(n2w 74)
(YaZ s(n2w 74))z r Yet9 eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args Check Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(YDF QG.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrI,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached QG.entry_call initial YrI en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YetA en u ex(proj1 Mx)Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(YQw++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _)blob_catalog_keys k I)as Checked.
exact(YbI k _(Ybx k 10)_ Checked en u _(proj1 Mx)Body). }
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;apply W;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Key by(cbn;tauto);exact Ex|split;[rewrite Key by(cbn;tauto);exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Key by(cbn;tauto);exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Key by(cbn;tauto);auto.
+split;[intros k I;rewrite Key by(apply in_or_app;auto);exact(Kx k I)|].
intros a A Bnd;exact(eq_trans(W a A)(Wx a A Bnd)).
Qed.
End Qb4E.
Module Qb4F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Open Scope N_scope.
Theorem YetF {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped a ->Yo a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a ->
(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(YgM a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_&_&Limit);pose proof(Before x W);apply Words;lia.
Qed.
Theorem YetG {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped a ->Yo a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(YA,a)=(None,out) ->
(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YetF;eassumption.
Qed.
End Qb4F.
Module RegisteredStackPhrase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Import Qb4F QEL QeF Qe0 Qei QZ Qbn Qah.
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YetH(s:state 64 F):=reg s/\ Ya5 s ev rec/\
forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:Yl t=Yl s ->YetH s ->YetH t.
Proof.
intros Frame(R&St&W);split;[exact(Ygb s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(Yh7 s t ev rec);[exact(f_equal(@Yy F)Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem YetI stmt s t o fuel:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YetH s ->evaluate(stmt,s)=(o,t) ->YaX o ->YetH t.
Proof.
intros Check M Fr Owned Room Before(R&St&W)Run Flow.
destruct(Ytj stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1&Keys&Low).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YetF s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M Ptr Owned Room Before Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low p(N.le_trans _ _ _ B Max))R)as(R1&W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.
Module Qb4G.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH.
Open Scope N_scope.
Import Qt6.
 
Definition YRk(lo:N)(prior:list table_instance):=forall p,Yf8 prior p ->lo<=w2n p.
Lemma YetJ lo:YRk lo[].
Proof. intros p(src&I&_);destruct I. Qed.
Lemma YetK lo prior fresh:YRk lo prior ->lo<=w2n(Yx fresh) ->YRk lo(fresh::prior).
Proof.
intros Fl Lo p(src&I&A&B);destruct I as[<-|I];[rewrite<-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.
 
End Qb4G.
Module Qxq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm.
Import QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Import QES QmI.
Import QN QQ SiteTracker QJ Qao QU QaI QtH QgU QA1 QaD Qad Qaw QeA Qbb QaZ Qi6 QdI QbB Qbe Qah QEY Qi5 Qjq Qj0 Qeq QtW Qd0 QcA QzJ QZ QlJ.
Import alignment.
Import Qd6 Qcd QpB QfH QaP QeA Qan Qsq QeU Qih QnV Qmg Qay Qak QhK Qbb Qbe QES QLr Qbd QBQ.
Import QCy QGZ QGc QAS Qn6 Qb5 Qby QaA Qap QlP Qax Qbr QIS QzE QN FirstDirectRows QgH QaW QaQ Qar Qa6 Qbv QaD.
Open Scope N_scope.
Import QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4 Qxm.
Import QEY Qac Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo.
Import Qa9 QaH QeQ QjS QGl QLu QFF Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL Qjq QzE QNH QkZ Qayf QQE QPd QOu QIX QiN QGS Qawg QIf Qaq QtH QZ Qbo.
Local Opaque Yh guestAst evaluate.
 
Import QxL Qb4G.
 
Definition Yrx {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbH/\
YOI x tx floor log kbuf address prior(w2n rn) /\
YsE x log(w2n rn)(Ywg x tx address prior) /\
Yao x bs pl rows n bo arr tx log builder msg fence first/\Yt2 x tx log/\
Yum x bs pl rows n bo arr tx log builder msg fence first L/\
(forall p,Yf8 prior p ->exists q,List.In q L/\Yx q=p).
Lemma YUh {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yrx x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->YrV x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn&L&R);exists rn,prior,L;exact R. Qed.
Lemma YetL {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:YrV x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,Yrx x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn&prior&L&R);exists prior,rn,L;exact R. Qed.
 
Definition YjM {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior,Yrx x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\YRk lo prior.
Lemma YetM {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:YjM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YrV x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior&R&_);exact(YUh x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.
Lemma YI2 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yl y=Yl x ->Yrx x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->Yrx y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn&L&N&Cap&D&T&R&O&E&Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YeMo x y _ _ _ _ _ _ _ Fr D).
- change(YsE(Yl y)log(w2n rn)(Ywg(Yl y)tx address prior));rewrite Fr;exact T.
- exact(YeZG x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(YeZZ x y _ _ Fr O).
- exact(YeZa x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.
Theorem YetN {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yrx x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yrx y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn&L&N&Cap&D&T&R&O&E&Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Yc3 x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(Yea7 x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry&Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(Yea8 x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Yc3 x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeLO x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;apply Keep;unfold YB in Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- lia.
-- pose proof(YiS x hp outer b n0 Tro Seg);lia.
-- pose proof(YiS x hp r b n0(proj1(Rws r Ir))Seg);lia.
+intros i I C0 C16.
rewrite(YeaE x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(YeaE x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(YeaE x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+exact(YeaF x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(YeaF x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(YeaE x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeaE x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeaE x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yj in*;rewrite Keep;[exact Gc|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Lemma YVa {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yl y=Yl x ->YjM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YjM y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior&R&Fl);exists prior;exact(conj(YI2 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End Qxq.
Module QDg.
Import QaU Qbk Qsk QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Import Qb4F QEL QeF Qe0 Qei QZ Qbn Qah.
Import RegisteredStackPhrase Qat QaE QBF Qe5 Q9c QdH QaJ Qde QwG.
Import Qag.
Import Ast.
Import QN QT Qf5.
Local Opaque evaluate Yh dispatcher guestAst.
Import QxL QNV Q7y QaD QkZ Qe0 Qki Qar Qdv.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:= (fun x:state 64 F=>YrV x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
End RollbackDispatch.
End QDg.
Module Qb4H.
Import QaU Qbk Qsk QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Import Qb4F QEL QeF Qe0 Qei QZ Qbn Qah.
Import RegisteredStackPhrase Qat QaE QBF Qe5 Q9c QdH QaJ Qde QwG.
Import Qag.
Import Ast.
Import QN QT Qf5.
Local Opaque evaluate Yh dispatcher guestAst.
Import QxL QNV Q7y QaD QkZ Qe0 Qki Qar Qdv.
Import asm.
Import panLang.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan Qsq QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS Qb5 Qby Qap QlP Qax Qbr QIS QN Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC Qds QKw QKm QKU Qab QI4 Qxm.
Import QEY Qac Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo.
Import Qa9 QaH QeQ QjS QGl QLu QFF Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QzO QIm QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu Qah QOY Ql5 Qo0 Qkt QaP QQf Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 Qjq QzE QNH QkZ QPx QNV QPg QQy QSK Qayg QHZ QEX QDL QCX Qt6 QdY Qayf QQE QPd QOu QIX QiN QGS Qawg QIf Qaq QtH QZ Qbo QxL Qxq QDg Q7y Qb4G.
Theorem YetO {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:YjM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YjM y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&R&Fl)Hf Kj Kl Kc Bf Af;exists prior;exact(conj(YetN x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.
Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P:= (fun x:state 64 F=>YjM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YetP(s t:state 64 F)stmt r:P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YetO s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem YetQ(s t:state 64 F)(op:word 64)ev rec:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->P z/\Ya5 z ev rec) ->evaluate(YA,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&_).
exact(YVa z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Ez&Cz&Bz&Sz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
apply(YVa u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(YetP entry u YmF _(YVa z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _(YmF,entry)(proj1 Mz)_ _ _ Body);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End FlooredDispatch.
Theorem YetR {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbH ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YOI e tx floor log kbuf address prior(w2n rn) ->YsE e log(w2n rn)(Ywg e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YJ ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yao e bs pl rows n bo arr tx log builder msg fence first ->Yt2 e tx log ->Yum e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,Yf8 prior p ->exists q,List.In q L/\Yx q=p) ->witer QkZ.journal_guard journal_body e w ->Yrx w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(YedX e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After(conj Re(conj OH(Yea4 e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,(List.filter(fun r=>bool_decide(Yau r=32))rws).
assert(Cc:w2n count<=YbH)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(Yx5 log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yj w(Yg2 log i)off=Yj e(Yg2 log i)off).
{ intros off O;unfold Yj;apply Keep;right;unfold YB;rewrite Yq by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yj in*;rewrite Keep;[exact Gc|left;unfold YB;rewrite Yq by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
 
Theorem YetS {F}(mid ep:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped mid ->YjM mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YJ ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->evaluate(epilogue_call,mid)=(None,ep) ->YjM ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(Y9Q mid ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- exact(YVa mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(YVa w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior&Rm&Fl);exists prior;split;[|exact Fl].
destruct(YI2 mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YetR e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Qb4H.
Module Qb4I.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QawA Qf6 Qas Qa3 Qaq Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag QQ QG QN QT QJ Qaf QU Qae Qad Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_htab_set).
Import Q2N QWL QaI QawB Qb3 QA6 Qbh Qfh Qa3 Qiv Qdi.
Lemma YetT {F}(s t:state 64 F)hp top tab segments records zones r q:YcM s hp tab segments records zones ->Yud segments records zones r ->Ybd t top q ->Yx q=Yx r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->Yud(Ywc segments hp top)records zones q.
Proof.
intros Dir Sep(Base&W&Wide&Live)Addr Origin.
pose proof Dir as(P&Name&Floor&Bounds&I& [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->Ywc segments hp top b n)by(intros b n S;unfold Ywc;destruct(decide _);[left|];exact S).
assert(Old:forall p n,YZ r p n ->YwU(Ywc segments hp top)p n/\YeBw records zones p n).
{ intros p n R;destruct(Sep p n R)as((b&len&S&L&H) &A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(Ycw _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
assert(Header:b=Yx q/\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
destruct Lay as((F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _(or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold Ywc;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+intros ad A;destruct(Rows ad A)as(b' &n&S&L&U);specialize(Bounds b' n S);left;lia.
+intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qb4I.
Module Qb4J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QawA Qf6 Qas Qa3 Qaq Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag QQ QG QN QT QJ Qaf QU Qae Qad Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_htab_set).
Import Q2N QWL QaI QawB Qb3 QA6 Qb4I Qb2v Qcp.
Theorem YetU {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall x,Ycz key(Yau dst)x ->exists b n,Ym0 owns rows b n/\YB b n x) ->w2n key+Yau dst<=dimword 64 ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP s hp dst ->Yc1 s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yud segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Ywc segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Ypc hp segments records zones more records zones/\
YaP t top(YdD dst arrays) /\Yc1 t top owns(YdD dst arrays::rows) /\
(forall r,List.In r(YdD dst arrays::rows) ->Yud more records zones r) /\
(forall b len a,Yen s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,Ym0 owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yen s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Yc1 s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCc s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ynk s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,Ycz key(Yau dst)x ->exists b n,Ym0 protected rows b n/\YB b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YeoL s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Ywc segments hp top).
assert(Shape:more=segments \/(more=Ypn segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Ywc;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yps s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yar _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YetT s t hp top directory segments records zones dst(YdD dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4J.
Module Qb4K.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas QaI Ql7 Qa3 Qatq Qh3 Qcj Qbh Qb3 QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP.
Open Scope N_scope.
Import QFF Qcp Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qme Qb2v.
Import finite_map.
Import panLang.
Import QawA Qf6 Qas Qa3 Qaq Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag QQ QG QN QT QJ Qaf QU Qae Qad Qab Qaa Q2N QWL QaI QawB Qb3 QA6 Qb4I Qb2v Qcp Qb4J.
 
Theorem YetV {F}(s t:state 64 F)hp owns r rows key value ret:YaP s hp r ->Yc1 s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->YoU(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcX(table_arrays_at r))(table_stride r)key(Yau r) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdD r new=r \/w2n hp<=w2n(array_keys new)) /\YaP t stop(YdD r new) /\Yc1 t stop owns(YdD r new::rows) /\
forall b n a,Ym0 owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yaw(Ym0 owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ym0 owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(Ycw _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,Ym0 owns rows b n ->YB b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Ykr s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End(proj1(Yfk _ _)Full b n O)C). }
destruct(YoX s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (YdD r a=r \/w2n hp<=w2n(array_keys a)) /\
YaP t stop(YdD r a) /\Yaw(Ym0 owns rows)(YdD r a)).
{ destruct(YeKl s t hp r key value ret Row H Ah Hi Q M T K V Run)as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(YqT _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeZE t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=YdD r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(YlA s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YBD;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
Local Abbreviation body:=(Yi guestFn_htab_set).
 
Theorem YetW {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YoU(Yx dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(YcX(table_arrays_at dst))(table_stride dst)key(Yau dst) ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP s hp dst ->Yc1 s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yud segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Ywc segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdD dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YcM t top directory more records zones/\Ypc hp segments records zones more records zones/\
YaP t top(YdD dst arrays) /\Yc1 t top owns(YdD dst arrays::rows) /\
(forall r,List.In r(YdD dst arrays::rows) ->Yud more records zones r) /\
(forall b len a,Yen s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,Ym0 owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yen s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Yc1 s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCc s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ynk s hp directory segments records zones Dir b len Piece)]. }
destruct(YetV s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Ywc segments hp top).
assert(Shape:more=segments \/(more=Ypn segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Ywc;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yps s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yar _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YetT s t hp top directory segments records zones dst(YdD dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4K.
Module Qb4L.
Import Qa2 Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qf6 Qas Qaq Qae QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaI Qb9.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qcp QIf Qb4K QkZ QaD QtH QCw Qo0 Qkt Ql5 Qac Ql7.
 
Definition YetX {F}(x:state 64 F)log b len(extra:word 64->Prop):=exists hp items count,Yo x hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals x)journal_key=Some(ValWord count) /\
Yc1 x hp(fun c k=>(c=b/\k=len) \/ (c=log/\k=YJ))items/\
List.NoDup(map Yx items) /\
(forall i tab,w2n i<w2n count ->Yj x(Yg2 log i)0=Word tab ->List.In tab(map Yx items)) /\
(forall t,extra t ->List.In t(map Yx items)).
Definition YetY {F}(x:state 64 F)log b len:=YetX x log b len(fun _=>False).
Lemma YetZ {F}(x y:state 64 F)hp owns items:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->Yc1 x hp owns items ->Yc1 y hp owns items.
Proof.
intros Mem Dom Byte(Rows&Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YlA x y hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma Yeta {F}(x y:state 64 F)log b len extra:Yl y=Yl x ->YetX x log b len extra ->YetX y log b len extra.
Proof.
intros Same(h&items&count&P&A&L&N&Gr&ND&C&Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold Yo;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _(conj ND _)))))).
- exact(YetZ x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold Yj;rewrite Mem;exact C|exact Covered].
Qed.
Lemma Yetb {F}(s t:state 64 F)hp owns items tab key rv r:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yc1 s hp owns items ->List.NoDup(map Yx items) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->List.In tab(map Yx items) ->Yx r=tab ->YaP s hp r ->YXZ hp r key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
(evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,Ya s(strlit "value")value/\evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->exists stop items',Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz/\
Yc1 t stop owns items' /\map Yx items'=map Yx items/\
(forall b n a,owns b n ->YB b n a ->memory t a=memory s a) /\
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q&Eq&I).
assert(q=r)by(apply(Ya8 s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre&post& ->);rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
pose proof(YvN s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(Yd50 s t hp owns pre r post Gr ND D B Writes(proj1(Yd60 s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G&W).
exists hp,(pre++r::post).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(YbI journal_key _(Ybx journal_key 10)(Yi guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Del).
- assert(Ne:forall q,List.In q(pre++post) ->Yx r<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx r)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YA2 s hp owns _(r::pre++post)
(fun a=>proj2(middle_members pre post r a))Gr)as Group.
destruct(YetV s t hp owns r(pre++post)key v rv Row Group Ne Bounds(YeLT hp r key J)H Al Lim M T K V SetRun)as(top&arrays&P&At&Span&Origin&Ready&Members&Keep).
exists top,(pre++YdD r arrays::post).
refine(conj P(conj At(conj(proj2 Span)(conj _(conj _(conj _ _)))))).
+exact(YA2 t top owns _ _(fun a=>proj1(middle_members pre post(YdD r arrays)a))Members).
+rewrite !map_app;reflexivity.
+intros b n a O A;exact(Keep b n a(or_introl O)A).
+exact(YbI journal_key _(Ybx journal_key 10)(Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)SetRun).
Qed.
Import QZ.
Lemma Yetc {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:YetX w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->88<=w2n log ->w2n log+YJ<=w2n hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=YbH ->w2n(count-n2w 1)%w<w2n count ->Yj w(Yg2 log(count-n2w 1)%w)0=Word tab ->Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en ->Yo en hp ->Yx r=tab ->YaP en hp r ->YXZ hp r key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yi guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value/\evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YetX fin log b len extra/\forall a,YB b len a ->memory fin a=memory w a.
Proof.
intros(h&items&c&P&Al&Lim&N&Gr&ND&C&Covered)Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as<-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold Yo in E,H;rewrite H in E;injection E as<-.
assert(Ge:=YetZ w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(Yetb en fin hp _ items tab key rv r M H Al Lim Ge ND
ltac:(intros base bytes[[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]])
(C _ _ Lt Tab)Addr Row J T K Run)as(top&items' &Ptr&A&Max&G&Eq&W&Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _(conj G(conj _ _)))))).
+rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+now rewrite Eq.
+split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(Yx5 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B&U).
unfold Yj in*;rewrite(W log YJ _(or_intror(conj eq_refl eq_refl)))in Slot.
*now rewrite Mem in Slot.
*unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.
Definition YIL {F}(x y:state 64 F)log:=forall b len extra,88<=w2n b ->24<=len ->(forall hp,Yo x hp ->w2n b+len<=w2n hp) ->YetX x log b len extra ->YetX y log b len extra/\forall a,YB b len a ->memory y a=memory x a.
Lemma pass_frame {F}(x y:state 64 F)log:Yl y=Yl x ->YIL x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(Yeta x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.
Lemma Yetd {F}(x y z:state 64 F)log:Yl z=Yl y ->YIL x y log ->YIL x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr&W).
split;[exact(Yeta y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qb4L.
Module Qb4M.
Import QaU Qbk Qsk QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Import Qb4F QEL QeF Qe0 Qei QZ Qbn Qah.
Import RegisteredStackPhrase Qat QaE QBF Qe5 Q9c QdH QaJ Qde QwG.
Import Qag.
Import Ast.
Import QN QT Qf5.
Local Opaque evaluate Yh dispatcher guestAst.
Import QxL QNV Q7y QaD QkZ Qe0 Qki Qar Qdv QDg QiX Qa2 Qbu Qde Qeh QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Import QCx.
Definition YR5(op:word 64):bool:=match YfU op dispatcher with|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys|_=>false
end.
Lemma YR9 {F}(s t:state 64 F)op:mapped s ->eval s Yaq=Some(ValWord op) ->YR5 op=true ->evaluate(YA,s)=(None,t) ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold YR5 in Check;destruct(YfU op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(YkY _ _ _ R(YaZ s op)eq_refl)as(_&Same&_);rewrite Same in Exec.
exact(YbI key _(Ybx key 8)p(proj1(forallb_forall _ _)Check key In) (YaZ s op)z r(proj1 M)Exec). }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run).
- pose proof(YQ _(YaZ s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run)).
exact(YbI key _(Ybx key 6)YmF
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
Lemma Yete b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->YR5(n2w b)=true.
Proof.
intros[Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b[144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall(fun n=>YR5(n2w n))_)_ b In);vm_compute;reflexivity.
Qed.
End Qb4M.
Module Qb4N.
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
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq QsX Qf7 QF4 QtX QatU QWg QW3 QWX QXC Qawf Qas Qcp QmF QtF Q7e QI9 Q0a Qkt Ql5 QeQ QuP Qfh Qiv Qa3 Qbc Qeo QnH QIE QgZ QjQ QaH Qdi QdO QQ QTj Qwa Qzm Qawd Q4i QatP Qat1 QbQ QcC Qgh Qfp Qdy Qqh Qlh QfU QBM QcQ Qawe QarL Qb3 QJ Qaf QbN QG Qac QgO Qjf QCg Q1f QiN Qaw Qfv Qhv QXA QGA QYq Q0j Qawi QQe Qoy Qip Qdk QaS Qp2 Q8n Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QaQ Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe Qpr Q7Y QaEd QaE5 QKc QBN Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf Qaxg Qab QsL Q1K QeE QA6.
Import QbX Qbt ProtectedGlobal QdP Qaqj Qam QcH Qa2b QaE2 Q3x.
Import QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw QgV Qaxi QdH Qaxj Qaxk QXB QXj Q3y QaY2 Qd4 QaW QkR Qau Qbd Qhi QaY3 QaY4 QeS QaCE Qev QarV QNl Qbq QbA QyJ QbP Qbs Qk4 Ql7 Qf6 Qatr QauA Q7c Qdr Qacp Qaql QN9 Qaqm Q6E Qarv Qxz Qbj Qass QyY Qau8 Qau9 Qast Qary QLz Qard Qaru Qarr QKN Qarz Qare QuY QaYI QjS QZW QeM QnP Qiy QbH Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD QdU Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg Qn8 Qmb Qji Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 QaM Qcs Qco QfR QfX QsC Qqp Qow QqO QMQ Qc4 Qdx Qmd Qrh Qfl Qeu Qfk Qe6 QdJ QAd QDB QEu QDW Qmn QcG QbW Qg5 QRN Qh0 QVZ Qik QJO Q78 QrU Qa0a Q5q Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q6K Q4d QwB Qpc Qa11 QeY Qa0W Qfi Qy2 QaHm Qeb Qgg Qc6 QqE Qp5 Qly QnK QvB Qfn QiH Qcy QAe Qdm QeK Qem QcE Q79 Q8U QHX Q8t Qk2 Q4Z Q8V QaNl QjO Qb9 Qcj Qkm Qaap Qgs QfD Qha Qg3 Qbv Qa7 Qbi Qf3 QfC Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QeB QdQ Qdl Qc9 QfB QeL Qft Qf8 Qgb QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qaz QfA Qff Qb7 Qf0 QaD Qdc Qh3 Qcm Qb1 Qgr QcK QiS Qkn QdA Qgc Qgn Qcz Qj5 QgN Qc0 Qart Qars Q2M QiQ Qarx Qark Qarj Qaro Qarp Qaqh Qarq QaeL Qgu QbG Qvu QabV QSl Q3G QVz Qabb Qabf Qabc QoX Qof QQc Quc QQA QSd QIp Qa1 Qr5 QQ6 QaAq QaAy QaJU QaJd QMZ QaJb QaJe QaJf QaJg QaJi QaAw QaJh QaAt QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk QaZR QaZS QaZT QYh QaJo QaJr QaZV QaZU QaZW Qaat Qaav Qaaw QaZp QaZk QaZd QaZg Qaax QaJV Qaay Qaaz Qab2 Qgo Qcw Qkr QaXH Qix QTd QmO QDX QJy QaXz Qah7 Qqt Qaxl Qaxm Qaxn Qaxp Qaxr QcF Qaxo Qaxs QaNK QA3 Qvt Qpw Qpj QLf QLb QpR Qxw QLS QLJ Q8s Qcv Qanr Qb8 QaXX Qbg Qne Q7Z QaWx Qu7 QOh Qaxu Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QlZ Qay2 Qay3 Qay4 Qay5 Qay6 QGa Qar Qay7.
Import Qay8 Qpy QtD FrameIterationWork QaJ QbZ Qba.
Import Qay9 Qc2 QHq Qig QCn QsG QA7 QwT Qdu QasA Qasd Qaso QfE Qsh QvJ Qas3 Qasp Qasq Qasl QVh QX8 Qasr Qasu QauB Qau0 Qjs QdW Qdh Qoh QBD Qhz Qq7 QauC Qfd QkS QZE QTx Qats QkB Qzn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition Yetf {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp(Ydo(Ybq bs pl rows n log bo arr region tx)tx)(old++fresh) ->exists r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) /\Yau r=60/\w2n arr+128<=w2n(Yx r) /\
YaB s hp r/\Yaw(YMr bs tx(old++fresh))r/\Yaw(fun b len=>b=buf/\len=64)r/\
Yud segments records zones r.
Lemma Yetg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yl t=Yl s ->Yetf s bs pl rows n bo arr tx log builder buf segments records zones ->Yetf t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(Yetf(Yl t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qb4N.
Module Qb4O.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QHq Qats Qcj Qasu QbP.
Import Qig QkS Qoh QauE Qb4N Qkm.
 
Theorem Yeth {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yaw external item) ->Yetf s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yetf t bs pl rows n bo arr tx log builder buf next records zones/\
(exists hp top r,Yo s hp/\Yo t top/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) /\
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\
YaB s hp r/\YaB t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&B&Y&ND&Gr&Bounds).
destruct(Index hp old fresh H B Y Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(extra:=fun b len=>YZ r b len \/external b len).
assert(Extra:forall h,Yo s h ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P b len[Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold Yo in P;rewrite H in P;injection P as<-.
destruct Ready as(L&_&Wide&Content);exact(Yhi s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])xs ->List.Forall2(YaR s tx)tx_rows ys ->YdQ s h owns(xs++ys) ->forall item,List.In item(xs++ys) ->Yaw extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(Yp3 s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YV in*;tauto. }
assert(Orig:Ya1 s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaR s bs)(block_rows++[YaF])xs ->List.Forall2(YaR s tx)tx_rows ys ->YdQ s h owns(xs++ys) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(xs++ys) /\Yx q<>tab/\YZ q b len) /\YB b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b&len&R&W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(YeBs s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top&os&fs&P&Align&Hi&Bo&Tf&Full&Grow&Keep&_).
assert(SameName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(exact(Yar _ _(proj1 storage_allocation_keeps_index) (Yi guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:YaB t top r).
{ pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(YfL s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yo in P';rewrite P in P';injection P' as<-.
destruct(Yp3 t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+exact ReadyAtExit.
+split;[|split;[exact Scratch|]].
*intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- destruct(proj2(proj1 Full q In)c k b len(or_intror(or_introl Seg))Sq);unfold YV;auto.
*intros b len Piece;destruct(SeparatedRanges b len Piece)as((p&size&Owned&L&U) &Away).
split;[exists p,size;auto|exact Away].
Qed.
End Qb4O.
Module Qb4P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import QarV Q7c ProtectedGlobal Qdd Qasl QNl QaP.
Import QHq Qau0 QbP QgJ Qaz Qk2 Qbb Q8C Qig Qac QauD Qb4N Qkm.
 
Theorem Yeti {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya1 s bs pl rows n bo arr tx log builder ->Yetf s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->Yetf t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&Catalog).
pose proof(QgJ.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Globals,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YB in Bound;lia.
- unfold YB in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YV,buf in*;unfold YB in Cell;lia. }
destruct(YeDP s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfL s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Yde s hp r b len Ready Seg);unfold YB in Cell;right;lia.
Qed.
End Qb4P.
Module Qb4Q.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QsG Qb4N Qkm QCn.
Example witness_preserves_storage_index:forallb(Qag.entry_ok(Yag true)YqG)(functions guestAst)=true/\keeps_key(Yag true)YqG after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Lemma Yetj {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya1 en bs pl rows n bo arr tx log builder ->Yo en hp ->Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->Yetf en bs pl rows n bo arr tx log builder buf segments records zones ->Yetf last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaR last bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaR last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:YdQ last next owns(old++fresh)).
{ apply(Yxd en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Yde en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YV(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YV in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yo in P;rewrite H in P;injection P as<-.
destruct(Yp3 last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfL en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Yde en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qb4Q.
Module Qb4R.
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
Import Parameters.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf QfU Qdy QcQ Qdi QdO QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qaq Qgh Qb3 QdB QY Qef QaH Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y Qlh QcC QaY2 QaQ Qd4 QaW QbQ QkR Qau QlD Qbd QaB QaY Qhi QaY3 QaY4 Qag QfS QeS QaCE Qev QarV QNl Qbq Qa9 Qas QbA Qa3 QyJ QaI QbP Qbs Qk4 Qfh Ql7 Qf6 Qatr QauA Qc5 QgA Qay Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L Qou QdP QsX Qaqj Qak Qlk QsU Qf7 Qbm Q4i Qfc Qam Q7c Qdr Qbt Qacp Qaql QN9 Qab Qaqm QeE Q6E Qarv Qxz Qax Qbj Qass Qao Qcl QyY Qau8 QGn Qau9 Qast Qary QLz Qard Qaru Qcp Qarr QuP QKN QaN Qarz Qare Qoy QuY QaYI.
Import QjS Qp2 QeQ QZW Qbh ProtectedGlobal QeM QnP Qiy QbH Qf4.
Import QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir QeD QdU Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN Qap QpO Qqg QfI QaZ QcX Qn8 Qmb Qji Qa5 Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 QaM Qcs Qco QfR QfX QsC Qbr QbX Qqp Qow QqO Qa4 QMQ Qc4 Qdx Qmd Qrh Qfl Qeu Qfk Qe6 QdJ Qdq QAd QDB QEu QDW Qmn QcG QbW Qg5 QRN Qh0 QaE QjU QMh Qpm QQi QVB QVQ Qzm QTj QtX QF4 Qwa QSe QVa QUA QSu QWf QsL QVZ Qik QJO Q78 QrU Qa0a Qa0L Q5q Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q6K Q4d QwB Qpc Qa11 QeY Qa0W Qfi Qy2 QaHm Qfw Qew QaE1 QPf QaX QbC QvQ QaE2 Q3x QaE3 QXA QaER QgQ QGA QqF Q8R QaES Qos QaCL QYq QaET QbB Qeb QCg Qgg Qc6 QqE Qp5 Qly Qv2 QnK QvB Qfn QiH Qcy QAe Qdm QeK Qem QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaNl QjO Qb9 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
 
Import Qkm.
Definition Yetk {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=exists hp ix,Yo s hp/\aligned 3 hp/\w2n h0<=w2n hp<=w2n Yz/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\Yau ix=60/\YaB s hp ix/\Yaw(Yuu owns buf)ix/\Yx ix=Yx ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma Yetl {F} ref h0 buf owns(s t:state 64 F):Yl t=Yl s ->Yetk ref h0 buf owns s ->Yetk ref h0 buf owns t.
Proof.
intros E(hp&ix&H&A&Rg&G&W&R&Sep&Addr&Orig).
exists hp,ix;split;[change(Yo(Yl t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)));now rewrite E|split;[exact W|split;[change(YaB(Yl t)hp ix);now rewrite E|auto]]].
Qed.
Section Alloc.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YV b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Context(ref:table_instance).
Lemma Yetm:forall s t rv,reached root start(YhH true)s ->Ya s(strlit "kb")buf ->Yetk ref h0 buf owns s ->evaluate(YhH true,s)=(Some(panSem.Return rv),t) ->Yetk ref h0 buf owns t/\Yb9 owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(Yn _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp&r&H&A& (Lo&Max) &Name&Width&Ready&Apart&Addr&Prior).
destruct(YeDc true s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye2Z true s en C Site)as(tab&key&val&Table&T&Kk&V).
rewrite(proj2(Yal _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as<-.
pose proof(YeDg true s en buf C K Site)as Arg.
destruct(Yph YbjK(YhH true)s en setter(w2n hp)setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YeO8 initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaB en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfL s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbD _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(Yhi s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(YeA0 true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site a);unfold YB in Cell;unfold YV in Ap2;lia. }
assert(Bounds:forall b len,Yuu owns buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YeDh en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl ltac:(pose proof(w2n_lt h0);lia)T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away2&Rel&Words).
assert(Glob:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true)).
{ exact(Yar _ _(proj1 storage_allocation_keeps_index)(YhH true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(YdD r arrays);split;[change(Yo(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(YaB(Yl t)top(YdD r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(YeA0 true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site x);unfold YB in Cell;unfold YV in Ap2;lia.
Qed.
End Alloc.
End Qb4R.
Module Qb4S.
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
Import Parameters.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf QfU Qdy QcQ Qdi QdO QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qaq Qgh Qb3 QdB QY Qef QaH Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y Qlh QcC QaY2 QaQ Qd4 QaW QbQ QkR Qau QlD Qbd QaB QaY Qhi QaY3 QaY4 Qag QfS QeS QaCE Qev QarV QNl Qbq Qa9 Qas QbA Qa3 QyJ QaI QbP Qbs Qk4 Qfh Ql7 Qf6 Qatr QauA Qc5 QgA Qay Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L Qou QdP QsX Qaqj Qak Qlk QsU Qf7 Qbm Q4i Qfc Qam Q7c Qdr Qbt Qacp Qaql QN9 Qab Qaqm QeE Q6E Qarv Qxz Qax Qbj Qass Qao Qcl QyY Qau8 QGn Qau9 Qast Qary QLz Qard Qaru Qcp Qarr QuP QKN QaN Qarz Qare Qoy QuY QaYI.
Import QjS Qp2 QeQ QZW Qbh ProtectedGlobal QeM QnP Qiy QbH Qf4.
Import QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir QeD QdU Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN Qap QpO Qqg QfI QaZ QcX Qn8 Qmb Qji Qa5 Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 QaM Qcs Qco QfR QfX QsC Qbr QbX Qqp Qow QqO Qa4 QMQ Qc4 Qdx Qmd Qrh Qfl Qeu Qfk Qe6 QdJ Qdq QAd QDB QEu QDW Qmn QcG QbW Qg5 QRN Qh0 QaE QjU QMh Qpm QQi QVB QVQ Qzm QTj QtX QF4 Qwa QSe QVa QUA QSu QWf QsL QVZ Qik QJO Q78 QrU Qa0a Qa0L Q5q Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q6K Q4d QwB Qpc Qa11 QeY Qa0W Qfi Qy2 QaHm Qfw Qew QaE1 QPf QaX QbC QvQ QaE2 Q3x QaE3 QXA QaER QgQ QGA QqF Q8R QaES Qos QaCL QYq QaET QbB Qeb QCg Qgg Qc6 QqE Qp5 Qly Qv2 QnK QvB Qfn QiH Qcy QAe Qdm QeK Qem QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaNl QjO Qb9 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Qkm Qb4R Qbh Qa3 Qdi Qae.
 
Definition Yetn(ai si:table_instance):=Yaw(YZ ai)si/\Yaw(YZ si)ai.
Lemma Yeto {F}(s:state 64 F)hp r:YaB s hp r ->forall c k,YZ r c k ->w2n c+k<=w2n hp.
Proof. intros(B&_&Wide&C)c k S;destruct(Yhi s hp _ _ _ _ C B Wide c k S)as(_&_&Hi);exact Hi. Qed.
 
Lemma Yetp {F}(s:state 64 F)hp r:YaB s hp r ->forall c k,YZ r c k ->
(c=Yx r/\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_&_&_&C);destruct C as(_&_&_&_&_&Shape).
assert(Lay:exists pos cap',YdI s(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(Yau r)(table_stride r)cap' /\cap'=YcX(table_arrays_at r)).
{ destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos&cap' & ((Hd&NE&OE) &K88&KN&_) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.
 
Import QcC QdO QBM QfU QaH.
Lemma Yetq {F}(s:state 64 F)tab off v v':Yan s tab off v ->Yan s tab off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma Yetr(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.
 
Lemma Yets {F}(s:state 64 F)stop tab size stride segs hp r:YzE s stop tab size stride segs ->YaB s hp r ->Yx r=tab ->forall c k,YZ r c k ->w2n tab<=w2n c/\w2n c+k<=w2n stop.
Proof.
intros(ks&ns&ord&half&L&Hd&_&_&_&_&_&End&_)(B&W&Wide&C)Addr.
destruct C as(_&_&_&_&EndR&Shape).
assert(LH:exists pos next,YdI s(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(Yau r)(table_stride r)(YcX(table_arrays_at r)) /\
Ydh s(Yx r)(n2w 0)next(YcX(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay&Hr&_)|(pos&next& ((Lay&Hr) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos&next&Lr&Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88&NO&OL) &K88&KN&_&_&_&S8&S32&S40&_&S48).
pose proof Lr as((H88' &NO' &OL') &K88' &KN' &_&_&_&S8' &S32' &S40' &_&S48').
pose proof(Yetq s tab 32 _ _ S32 S32')as Ek.
pose proof(Yetq s tab 40 _ _ S40 S40')as En.
pose proof(Yetq s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_&C80).
destruct(Hr 80(n2w(YcX(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_&C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt Yz);pose proof(w2n_lt stop).
assert(Ec:2*half=YcX(table_arrays_at r)).
{ change((2*half)mod dimword 64=YcX(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(Yetq s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply Yetr;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.
Import QeS QbP.
Example Yett:Yag false=strlit "bal_idx_accts" /\Yag true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem Yetu {F}(s:state 64 F)lo buf ai si ha hs:initialized_builder_tables s lo buf YvS ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) ->YaB s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) ->YaB s hs si ->Yetn ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct Yett as(Na&Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables YvS builder_name builder_size builder_stride]in Init.
destruct Init as(stop1&_&_&_&stop2&G2&_&E2&stop3&G3&_&E3&_).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(Yets s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(Yets s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_&HiA);destruct(SpS c k Sc)as(LoS&_);unfold YV;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS&_);destruct(SpA c k Sc)as(_&HiA);unfold YV;lia.
Qed.
End Qb4S.
Module Qb4T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah Qasq Qxz QbP QLz Qasl QVh QyJ QaI Qarv Qaql.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Qk4 QX8 QlG Qc1 Qasr Qast Qbh Ql7 Qbg Qbf Qaq Qag Qasu Qau8 Qau9 QauA Qev Qi3 QMQ Qiw QauB QHq Qau0 Qjs QdW Qdh Qoh QBD Qhz Qq7 QauC Qfd QkS QZE QTx Qig Qb4N Qkm Qb4S Qaxm Qb9 Qcj QeS QbP.
 
Definition builder_indices_apart {F}(s:state 64 F):=forall ai si ha hs,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) ->YaB s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) ->YaB s hs si ->Yetn ai si.
Lemma Yetv {F}(s:state 64 F)lo buf:initialized_builder_tables s lo buf YvS ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(Yetu s lo buf ai si ha hs Init). Qed.
 
 
 
End Qb4T.
Module Qb4U.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QHq Qats Qcj Qasu QbP.
Import Qig QkS Qoh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import QarV Q7c ProtectedGlobal Qdd Qasl QNl QaP.
Import QHq Qau0 QbP Qig Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Import alignment.
Import QgN Qdc.
Import QarV Q7c ProtectedGlobal Qdd Qasl QNl QaP.
Import QHq Qau0 QbP QgJ Qaz Qk2 Qbb Q8C Qig Qac.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgJ Qaz.
Import alignment.
Import QkB Qdh Qhz QkS Qfd Qcj Qau6 Qig QXQ QauE.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq QbP Qk4.
Import Qb4N Qkm Qig QauD QauE QauF QsG Qb4O Qb4P Qb4Q QCn.
Import Qb4T Qb4S Qaxm Qb9 Qcj QbA QXQ Q7c Qbb.
 
Definition Yetw {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=YqP s bs pl rows n bo arr tx log builder buf segments records zones/\
Yetf s bs pl rows n bo arr tx log builder buf segments records zones/\
builder_indices_apart s.
 
Lemma Yetx {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Ya1 s bs pl rows n bo arr tx log builder ->Yetw s bs pl rows n bo arr tx log builder buf segments records zones ->exists hp ai si,Yo s hp/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) /\YaB s hp ai/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) /\YaB s hp si/\
(forall b len,YZ ai b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\
(forall b len,YZ si b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\
Yaw(fun b len=>b=buf/\len=64)ai/\Yaw(fun b len=>b=buf/\len=64)si/\
w2n arr+128<=w2n(Yx ai) /\w2n arr+128<=w2n(Yx si).
Proof.
intros(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds)(Ia&Is&_).
destruct(Ia hp old fresh H B T Gr)as(ai&Na&Wa&Oa&Ra&Pa&Ka&_).
destruct(Is hp old fresh H B T Gr)as(si&Ns&Ws&Os&Rs&Ps&Ks&_).
assert(Span:forall r,YaB s hp r ->Yaw(YMr bs tx(old++fresh))r ->forall b len,YZ r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(Yde s hp r b len R Seg)as(L&E).
pose proof R as(Lo&_).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold YV in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.
 
Lemma Yety {F}(s t:state 64 F)ai si ha hs ha' hs':builder_indices_apart s ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) ->YaB s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) ->YaB s hs si ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaB t ha' ai ->YaB t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:Yx ai'=Yx ai)by congruence.
assert(Es:Yx si'=Yx si)by congruence.
rewrite(Ya8 t ha2 ha' ai' ai(YaQ _ _ _ Ra2)(YaQ _ _ _ Ra')Ea).
rewrite(Ya8 t hs2 hs' si' si(YaQ _ _ _ Rs2)(YaQ _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
Lemma Yetz {F}(s t:state 64 F):Yl t=Yl s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx ai)))in Ga.
change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx si)))in Gs.
change(YaB(Yl t)ha ai)in Ra;change(YaB(Yl t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
 
Lemma Yeu0 {F}(s t:state 64 F)hp r:YaB s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->YaB t hp r.
Proof. intros R D B K;exact(YeOE s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma Yeu1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yl t=Yl s ->Yetw s bs pl rows n bo arr tx log builder buf segments records zones ->Yetw t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia&Is&Ap);split;[exact(YeDo s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(Yetg s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(Yetz s t E Ap)].
Qed.
Theorem Yeu2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya1 s bs pl rows n bo arr tx log builder ->Yetw s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->Yetw t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia&Is&Ap)Globals D Byte Around.
split;[exact(YeDn s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(Yeti s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(Yetx s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))as(hp&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_&_&Oa&Os).
assert(K:forall r,w2n arr+128<=w2n(Yx r) ->YaB s hp r ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(Yde s hp r b len R Seg);unfold YB in Cell;right;unfold buf0 in*;lia. }
exact(Yety s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals)ltac:(now rewrite Globals)
(Yeu0 s t hp ai Ra D Byte(K ai Oa Ra))(Yeu0 s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma Yeu3 {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya1 en bs pl rows n bo arr tx log builder ->Yo en hp ->Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->Yetw en bs pl rows n bo arr tx log builder buf segments records zones ->Yetw last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia&Is&Ap).
split;[exact(YeF8 en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(Yetj en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(Yetx en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))as(h&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_).
unfold Yo in H,H0;rewrite H0 in H;injection H as<-.
assert(K:forall r,(forall b len,YZ r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) ->forall b len a,YZ r b len ->YB b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold YB in Cell;lia. }
exact(Yety en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks(Yeu0 en last hp ai Ra D B(K ai Sa))(Yeu0 en last hp si Rs D B(K si Ss))).
Qed.
Theorem Yeu4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yaw external item) ->Yetw s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yetw t bs pl rows n bo arr tx log builder buf next records zones/\
(exists hp top r,Yo s hp/\Yo t top/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) /\
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) /\
YaB s hp r/\YaB t top r) /\
(exists hp top r,Yo s hp/\Yo t top/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) /\
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\
YaB s hp r/\YaB t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia&Is&Ap)Ext Run.
destruct(YeDq s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)as(A& (h1&t1&ai&H1&T1&Ga&Ka&Ra&Ra')).
destruct(Yeth s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)as(S& (h2&t2&si&H2&T2&Gs&Ks&Rs&Rs')).
split;[split;[exact A|split;[exact S|exact(Yety s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem Yeu5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yaw external item) ->Yetw s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yetw t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@Yeu4 F);try eassumption.
Qed.
Theorem Yeu6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->Yetw s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yetw t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(Yeu5 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W].
Qed.
End Qb4U.
Module Qb4V.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qj7 QdW Qdh Qas Qaq Qa3 QbP Qb9 Qcj.
Open Scope N_scope.
Import Qm0.
 
Definition Yeu7 {F}(s:state 64 F)hp directory segments records zones ceiling:=Y46 s hp directory segments records zones ceiling/\
(forall item,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx item)) ->YaB s hp item ->forall b len,YZ item b len ->w2n b+len<=ceiling).
Lemma Yeu8 {F}(s:state 64 F)hp directory segments records zones ceiling:YcM s hp directory segments records zones ->w2n hp<=ceiling ->Yeu7 s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(YeFY s hp directory segments records zones ceiling Dir Bound)|].
intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(Yhi _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.
Lemma Yeu9 {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:YcM s hp directory segments records zones ->Yeu7 s hp directory segments records zones ceiling ->
(forall b len,Yen s hp directory segments records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaB s hp index ->YaB t top index ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx sindex)) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaB s hp sindex ->YaB t top sindex ->Yeu7 t top directory more records zones ceiling.
Proof.
intros Dir(Reads&SReads)Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(YeFZ s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:Yx item=Yx sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(Ya8 t top top item sindex(YaQ t top item Ready)(YaQ t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qb4V.
Module Qb4W.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgJ Qaz.
Import alignment.
Import QkB Qdh Qhz QkS Qfd Qcj Qau6 Qig QXQ QauE QauF Qb4N Qb4U Qb4V.
 
Theorem YeuA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Yetw s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->Yetw t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp&old&fresh&_&_&_&BsFit&TxFit&Bs&Ts&Block&Tx&_&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Ycz addr(record_key_size row)a ->exists b len,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(YnA addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Yetw en bs pl rows n bo arr tx log builder keybuf segments records zones)by(exact(Yeu1 s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(Yeu1 fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(Yeu6 en fin bs pl rows n bo arr tx log builder false row(Yx item)addr(n2w 1)rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
End Qb4W.
Module Qb4X.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb4Q QsG Qb4N Qb4U Qb4V Qb4W.
 
Theorem YeuB input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->Yetw en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yetw last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygg en).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y2z en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yar _ _ OK(_,en)C Check _ _ Run). }
apply(Yeu3 en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- exact(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- exact(Yar _ _(proj1 witness_preserves_storage_index)(after_block_read,en)C(proj2 witness_preserves_storage_index)_ _ Run).
Qed.
End Qb4X.
Module Qb4Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qav QZq QY9 Qxz QLz Qcy QX8 QTq QWW QWK QXn Qjg Qii QeE QdR QbN Qck Qjw QDP Qai Qag QvJ Qah Qa7 QT7 QE3 QgV QE2 Q1e QHq Qar QUK Qew Q0S QB8 QyY Q0D QMm Q0T.
Import alignment.
Import Qvj Q0i Q1g QTx Q1h QOE Qb9 Qcj QXQ Qaz QkB Qdh Qfd Qhz Qep Qd8 Qig Qac.
Import Qez Qb4N Qb4U Qb4V Qb4W Qb4X.
 
Definition YUD {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,YcM s hp directory segments records zones/\
YlB s hp bs pl rows n bo arr tx log builder segments records zones/\
Yetw s bs pl rows n bo arr tx log builder buf segments records zones/\
Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell.
Lemma YeuC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yl t=Yl s ->YUD s bs pl rows n bo arr tx log buf cell directory floor ->YUD t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(Yuc s t hp directory segments records zones Frame Dir).
- split.
+change(YlB(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(Yeu1 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qb4Y.
