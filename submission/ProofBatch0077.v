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

Module QXK.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QRc Qd5 QlS QVK QatE Qww Qat9 QA2 QmQ QWe Qfj Qdj Qzz QgS Q6u Qdp QdA.
Lemma Yeop {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len:
(forall p n,YSW s hp tab size stride parts p n ->w2n p+n<=w2n b) ->
Yno s hp tab size stride parts(fun _ p=>records p) ->
Yno s hp tab size stride(Yeak parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdE s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->
YvH parts tab stride ks ns ord cap ->YvH(Yeak parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(High:w2n ord+(cap+1)*8<=w2n b).
{ apply Ceiling;exists ks,ns,ord,pos,cap;split;[exact Layout|split;[exact End|split;[exact Min|split;[exact Installed|split;[exact Apart|right;right;right;auto]]]]]. }
destruct Layout as((Lo&Nodes&Order) &Keys&Rel&_);unfold YnB;repeat split;right;lia. }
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

Theorem Yeoq {F}(s:state 64 F)hp tab parts records zones fence bytes:
YcM s hp tab parts records zones ->
(forall p n,Yeo s hp tab parts records zones p n ->w2n p+n<=w2n fence) ->
(forall ad k p n,records ad ->zones ad k p n ->w2n p+n<=w2n fence) ->
88<=w2n fence ->24<=bytes ->w2n fence+bytes<=w2n hp ->
let more:=Yeak parts fence bytes in
YcM s hp tab more records zones/\Ycw more records zones fence bytes.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)Reads Zones Lo Wide End more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(Yeop s hp tab 20 24 parts records fence bytes(fun p n P=>Reads p n(or_introl P))Index)|].
refine(YeAo s s hp hp parts more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists fence,bytes;split;[right;auto|lia]|split].
+intros ad I;left;exact(Reads ad 40(or_intror(or_introl(conj I eq_refl)))).
+intros ad k p n I Z;left;exact(Zones ad k p n I Z).
Qed.
End QXK.

Module QIP.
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

Import Qbj Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QRc Qd5 QlS QXK Qbz Qty QeH Qdj Qfi Qem Qbb QqK Qayq QWe QVK.
Lemma Yeor parts records zones p n q size:
Ycw parts records zones p n ->w2n p<=w2n q ->w2n q+size<=w2n p+n ->
Ycw parts records zones q size.
Proof.
intros((b&cap&Known&Lower&Upper) &Recs&Lists)L U.
split;[exists b,cap;split;[exact Known|lia]|split].
- intros ad I;destruct(Recs ad I);unfold YU in*;lia.
- intros ad k base len I R;destruct(Lists ad k base len I R);unfold YU in*;lia.
Qed.
Lemma Yre {F}(s:state 64 F)hp r b n:
Ybe s hp r ->YZ r b n ->w2n(Yx r)<=w2n b.
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_).
destruct Layout as((Lo&Nodes&Ord) &Keys&Rel&_);intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma YH8 {F}(s:state 64 F)msg warm:
List.Forall2(YaR s msg)message_access_rows warm ->
w2n msg+176<=w2n(Yaa(memory s)msg 152) ->
w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->
forall r,List.In r warm ->w2n msg+176<=w2n(Yx r).
Proof.
intros W A B;inversion W as[|a r aa rs R Tail];subst.
inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yj s msg 152=Word(Yx r))in R;change(Yj s msg 160=Word(Yx q))in Q.
unfold Yaa in A,B;unfold Yj in R,Q;rewrite R in A,B;rewrite Q in B;cbn in A,B.
intros x[<-|[<-|[]]];lia.
Qed.
Theorem Yeos {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:
Y7 s bs tx msg fence first owns ->Yo s hp ->
Ycw parts records zones fence(w2n hp-w2n fence) ->
w2n msg+176<=w2n(Yaa(memory s)msg 152) ->
w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->
YAC s hp parts records zones msg.
Proof.
intros(h&os&fs&ws&H&Al&High&Bs&Tx&Low&M&End&Bg&Tg&Rows&Tr&Warm&Gr&_)Ptr Slab A B.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
split;[apply(Yeor _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(Yeor _ _ _ _ _ _ _ Slab).
- pose proof(YH8 s msg ws Warm A B r I);pose proof(Yre s hp r p n Ready Seg);lia.
- destruct Ready as(Base&Width&Wide&Live);pose proof(YcA s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
End QIP.

Module QfH.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qas Qbz Qyk QaR QIP QmQ QbR QbA Qbb Qaq QaA QaI QaO Qb9 Qdj Qae QU QbQ Qbt QaH.
Open Scope N_scope.
Definition Yby {F}(s:state 64 F)msg:Prop:=
forall hp index,Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
YaB s hp index ->forall b len,YZ index b len ->
YU b len msg 176/\forall warm r p k,List.Forall2(YaR s msg)message_access_rows warm ->
List.In r warm ->Ybe s hp r ->YZ r p k ->YU b len p k.
Theorem Yeot {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns:
YEX s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Y7 s bs tx msg fence first owns ->
w2n msg+176<=w2n(Yaa(memory s)msg 152) ->
w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->
Yby s msg.
Proof.
intros(h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)
(_&_&_&_&_&_&_&_&_&Fence&_)A B hp index Ptr Nm Ri b len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(YH8 s msg warm Warm A B r In).
pose proof(Yre s _ r p k R Piece);lia.
Qed.
End QfH.

Module Qb34.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qas Qbz Qyk QaR QIP QmQ QbR QbA Qbb Qaq QaA QaI QaO Qb9 Qdj Qae QU QbQ Qbt QaH.
Open Scope N_scope.
Import QfH QNM Qcj Qas Qb9.
Lemma Yeou {F}(s:state 64 F)msg hp h warm other r:
List.Forall2(YaR s msg)message_access_rows warm ->
List.Forall2(YaR s msg)message_access_rows other ->
(forall q,List.In q warm ->Ybe s hp q) ->
List.In r other ->Ybe s h r ->List.In r warm.
Proof.
intros B T R I Live;pose proof(in_map Yx other r I)as Item.
rewrite<-(Ye9Q s msg _ _ T),(Ye9Q s msg _ _ B)in Item.
apply in_map_iff in Item as(q&Eq&J).
assert(q=r)by(exact(Ya7 s hp h q r(R q J)Live Eq));now subst.
Qed.
Theorem Yeov {F}(s:state 64 F)msg hp index warm:
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
YaB s hp index ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe s hp r) ->
(forall b k,YZ index b k ->YU b k msg 176/\
forall r p n,List.In r warm ->YZ r p n ->YU b k p n) ->
Yby s msg.
Proof.
intros Name Ready Warm R Apart h ix H N I b k Seg.
assert(ix=index)by(apply(Ya7 s h hp ix index(YaQ s h ix I)(YaQ s hp index Ready));rewrite Name in N;now injection N).
subst ix;destruct(Apart b k Seg)as(M&W);split;[exact M|].
intros rs r p n B In Live S;exact(W r p n(Yeou s msg hp h warm rs r Warm B R In Live)S).
Qed.
End Qb34.

Module Qb35.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qas Qbz Qyk QaR QIP QmQ QbR QbA Qbb Qaq QaA QaI QaO Qb9 Qdj Qae QU QbQ Qbt QaH.
Open Scope N_scope.
Import QfH QNM Qcj Qas Qb9 Qb34 Qa5 QaO Qbj Qb2.
Lemma Yeow {F}(s:state 64 F)(hp:word 64)top r q b k:
YaB s top q ->Yx q=Yx r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
YZ q b k ->YZ r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
assert(L:exists pos,YdE s(Yx q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yau q)(table_stride q)(YcZ(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Theorem Yeox {F}(s t:state 64 F)msg hp top old index warm:
Yby s msg ->Yo s hp ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx old)) ->YaB s hp old ->
FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index)) ->YaB t top index ->
Yx index=Yx old ->(index=old \/w2n hp<=w2n(array_keys(table_arrays_at index))) ->
List.Forall2(YaR s msg)message_access_rows warm ->List.Forall2(YaR t msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe s hp r) ->(forall r,List.In r warm ->Ybe t top r) ->
Yby t msg.
Proof.
intros Before Ptr Limit Nm R Nt Rt Addr Origin Ws Wt Ready Now.
apply(Yeov t msg top index warm Nt Rt Wt Now).
intros b k Seg;destruct(Yeow t hp top old index b k Rt Addr Origin Seg)as[Old|New].
- destruct(Before hp old Ptr Nm R b k Old)as(M&Groups);split;[exact M|intros r p n I S;exact(Groups warm r p n Ws I(Ready r I)S)].
- split;[right;lia|intros r p n I S;right].
destruct(Ready r I)as(L&W&Wide&Live);destruct(YcA s hp _ _ _ _ Live L Wide p n S);lia.
Qed.
End Qb35.

Module QnK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbj QaR QeH QfH Qb35 Qas Qaq Qbp Qad QbA Qbb Qty Qdf Qem QdV Qje QRc QlS Qab QZ QQ QG QU QaI Qbt QaH Qae Qa5 Qn6 QkI QbR QY Qb9 QaA QcF Qbs QaW Qdc Qbd QaQ QbQ QaO QmQ Qd7.
Open Scope N_scope.

Theorem Yeoy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yby s msg ->owns fence(w2n first-w2n fence) ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Yby t msg.
Proof.
intros OffBound NotAA NotAK M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Is Region H Stop Al Span G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
destruct Tables as(h&os0&fs0&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YU b k msg 176 ->YB b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(YcA s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YU;lia|exact C]]. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact B].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact T].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaR t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaR s msg row item ->YaR t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:YcY t top owns((old++fresh)++ws0)).
{ apply(YkD s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
assert(Full:Y7 t bs tx msg fence first owns).
{ exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by(cbn;tauto);assumption. }
assert(Dt:YcM t top dir parts records zones).
{ eapply(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a C;destruct(Ync s hp dir parts records zones Dir b k Piece)as(_&_&End).
destruct(proj1 Heat)as(Cover&Rows&Zones).
apply Keep;[destruct C;lia|refine(Away b k a _ C);exact(YBW s hp dir parts records zones msg 176
(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rows Zones b k Piece)]. }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a S C;pose proof(Yda s hp index b k Ready S).
apply Keep;[destruct C;lia|exact(Away b k a(proj1(Is hp index H Name Ready b k S))C)]. }
assert(IName:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index)))by(rewrite G by(cbn;tauto);exact Name).
split;[|exact(Yeox s t msg hp top index index ws0 Is H ltac:(lia)Name Ready IName Ix eq_refl(or_introl eq_refl)
Warm Wt(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))) ].
assert(HeatT:YAC t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split;[exact Wt|]].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))|].
exact(Yeb3 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- eapply YkD;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Field&Slot)];[now left|right;exists i;split;[exact Field|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Before.
unfold YB;assert(i+8<=72)by(cbn in Field;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Packet HeatT).
Qed.

Theorem YGg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yby s msg ->owns fence(w2n first-w2n fence) ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Yby t msg.
Proof.
apply(Yeoy s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top 48);lia.
Qed.


Lemma Yx6 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owns fence(w2n first-w2n fence) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Yby s msg ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Yby t msg.
Proof.
intros M Mem G Dom Byte Owned(Scan&Ix).
pose proof(proj1 Scan)as(hp&old&fresh&warm&Ptr&Al&Max&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite G).
exact(YGg s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
M Scan Ix Owned Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)G)Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End QnK.

Module Qb36.
Import Base Classical.
Import words alignment.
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
Local Abbreviation catalog:=YbP.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

Import QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ QjP Qch Qbr Qdu Qxr Qlz.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeaP bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\YoV s bs bo arr).










End Stages.
End Qb36.

Module QZE.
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

Import Qlr Qanu Qana QuS.
Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR Qad QaH Qan Qa5 QaO QkZ Qbd Qd6 QaC Qf3 QY QZ Qa8 Qby QY9 Qavc QrN.
Theorem Yeoz {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx:
system_builder_geometry en bs tx arr buf floor ->
YFj en bo arr oldidx ->
FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
Yn9 t bo(w2n arr+128)[(56,arr);(64,idx)] ->
YeCN t pl rows n bs ->
YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->
YbP t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor]
(h&key&l&owner&old&H&K&L&Cap&Low&Before&End&Gap&Out&Read)
Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as<-;rewrite J in L;injection L as<-.
destruct Read as(B&_&Sponge&_&_&Apart&_);rewrite Bs in B;injection B as<-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YeHF t bs pl rows n bo arr tx log buf cell directory floor Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp&os&fs&Hp&_).
destruct(YeHD t bs pl rows n bo arr tx log buf hp Group Hp Sponge Apart)as(tab&R).
exists idx,hp,(YE bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End QZE.

Module Qb37.
Import panLang.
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

Import Qlr Qanu Qana QuS.
Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR Qad QaH Qan Qa5 QaO QkZ Qbd Qd6 QaC Qf3 QY QZ Qa8 Qby QY9 Qavc QrN QZE QeG Qa9 Qca Qah.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yep0 k:=if bool_decide(k=strlit "bal_key_buf")then Yhh else Ydj.
Example system_catalog_key_checks:
forallb(fun k=>forallb(Qah.entry_ok k(Yep0 k))(functions guestAst) &&
keeps_key k(Yep0 k)body)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yep1 {F}(en t:state 64 F)rv:
code en=Yi ->evaluate(body,en)=(Some(panSem.Return rv),t) ->
forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k.
Proof.
intros C Run k In;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k In)as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yap _ _ Closed(body,en)C Good _ _ Run).
Qed.
End Qb37.

Module QiD.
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

Import Qlr Qanu Qana QuS.
Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR QaH Qan Qa5 QaO QkZ Qbd Qd6 QaC Qf3 QY QZ Qa8 Qby QY9 Qavc QrN QrW Qgx Qa9 QJ Qac QbO QaS Qad Qbi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QfP QaR QaA QbG Qlz QgE QaI QOK Qyk QiC QmQ Q2v Qou Qv9 Qb37 Qbv QiK.

Lemma Yep2 {F}(s:state 64 F)bs tx msg fence first bo arr owns:
Y7 s bs tx msg fence first owns ->owns bo(Yc6 bo arr) ->
YoV s bs bo arr.
Proof.
intros(h&old&fresh&warm&H&A&Max&BL&TL&Fence&MH&End&Bs&Ts&Bind&Tr&W&Group&_)Own.
assert(Member:forall r,List.In r old ->List.In r((old++fresh)++warm))
by(intros r I;apply in_or_app;left;apply in_or_app;now left).
intros hp xs B Ready.
assert(E:xs=old)by(exact(Yvr s hp h bs _ xs old B Bind
(fun r I=>YaQ s hp r(Ready r I)) (fun r I=>proj1(proj1 Group r(Member r I))))).
subst xs;intros r I b len S;exact(proj2(proj1 Group r(Member r I))bo _ b len Own S).
Qed.

Lemma Yd0 {F}(s:state 64 F)bs tx msg fence first(owns small:word 64->N->Prop):
(forall b len,small b len ->owns b len) ->Y7 s bs tx msg fence first owns ->
Y7 s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Sub b len S)))].
intros r I;destruct(proj1 Gr r I)as(R&Away);split;[exact R|].
intros b len d size S Reg;exact(Away b len d size(Sub b len S)Reg).
Qed.

Lemma Yep3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp:
Yo s hp ->Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YEX s bs pl rows n bo arr tx log buf cell dir floor(w2n hp).
Proof.
intros H(top&parts&records&zones&old&fresh&index&T&D&B&Tr&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Fl&Bound&Regions&_).
unfold Yo in H,T;rewrite H in T;injection T as<-.
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeFV s hp dir parts records zones _ D(N.le_refl _)).
Qed.

Definition Yep4:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"].
Example wrapper_key_checks:forallb(fun k=>keeps_key k(Yep0 k)Ybf)Yep4=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yep5 {F}(s t:state 64 F)packet bs pl rows n bo arr tx log buf ws dir floor msg fence first stop owns:
mapped s ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
YkF bo arr pl rows n bs(fun c=>c=ws)s ->
system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns bo(Yc6 bo arr) ->
Y7 t bs tx msg fence first(Yah owns packet stop) ->
Yl8 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) ->
(forall a,YgS pl bo a ->memory t a=memory s a) ->
YkF bo arr pl rows n bs(fun c=>c=ws)t/\YoV t bs bo arr.
Proof.
intros M Run(Out&All)Geo Sk J Cover Gap Tables Scan Keep.
pose proof(All ws eq_refl)as(Payload& (idx&Journal) &_).
pose proof(proj1 Payload)as Bs.
pose proof Tables as(hp&old&fresh&warm&H&A&Max&BsEnd&TxEnd&Fence&Msg&Top&Bt&_).
assert(Names:forall k,List.In k Yep4 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k I)as C.
apply Bool.andb_true_iff in C as(Closed&_).
exact(Yap _ _ Closed(Ybf,s) (proj1 M)
((proj1(forallb_forall _ _))wrapper_key_checks k I)_ _ Run). }
assert(Pay:YeCN t pl rows n bs).
{ destruct Payload as(_&P&PE&R&RE&Row&Count);split;[exact Bt|].
repeat split;try assumption;unfold Yj;rewrite Keep by(unfold YgS;cbn[List.In];tauto);assumption. }
assert(Fields:Yn9 t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Journal as(h&key&j&owner&tab&_&_&_&_&_&_&_&_& (Bo&Bound&_&Fields) &_).
split;[rewrite(Yap _ _(proj1 block_output_name_checked) (Ybf,s)(proj1 M)eq_refl _ _ Run);exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact H|pose proof Geo as[_ _ _ Base _ High _];lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&Dom&Read);split;[exact Fit|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite Keep;[exact Read|]. unfold YgS;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto. }
pose proof(Yp3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 t bs tx msg fence first _ _(fun b len P=>match P with or_introl x=>or_introl(Cover b len x)|or_intror x=>or_intror x end)Tables))as Gr.
pose proof(YeHu s t bs pl rows n bo arr tx log buf ws dir floor idx idx(w2n hp)msg fence first
Geo Journal Sk Bs J Names Fields Pay Gr(Yep3 t bs pl rows n bo arr tx log buf ws dir floor packet _ hp H Scan))as Cat.
split;[split;[|intros c ->;exact Cat]|exact(Yep2 t bs tx msg fence first bo arr _ Tables(or_introl Gap))].
apply(YP6 t bo arr pl rows n bs ws _ Cat).
unfold Yj;rewrite Keep by(unfold YgS;cbn[List.In];tauto).
exact(Yefm s bo arr _ Out).
Qed.
End QiD.

Module Qb38.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QaA Qtc QbR QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qb30 QiC Qyk QaR QmQ Qad Q77 QiI Qb31 Qaa.
Theorem Yep6 {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,let more:=Yah owns packet stop in
let Inv:=fun u=>Y7 u bs tx msg fence first more/\
Yl8 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\table_heap_frame s en packet stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en/\
(Inv mid ->Inv t/\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeFi s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(Y8K s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(Yf9 mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr&Cat).
destruct(YeoT post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G&C&Words).
split;[exact(Yf9 last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
intros a End;change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qb38.

Module Qb39.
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

Import Qb31 QiI QaR QiC QcW Qtc QbG.

Theorem Yep7 {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->Yj s msg 24=Word ptr ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached Ybf s YdI route/\evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya route(strlit "msg")msg/\Yj route msg 24=Word ptr/\
Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
table_heap_frame s route packet stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\Y7 route bs tx msg fence first(Yah owns packet stop) /\
Yl8 route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf s)Run)
as(route&last&Path&Visit&Slots&E).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route YoZ Yhm s YdI route)in Steps.
destruct(YQK s route YdI msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQC(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(YjO _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YAJ s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YLG s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YAO key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(YbD _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
exact(Y8K s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End Qb39.

Module Qh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG Qaf Qaa Qac QU Qbv QeJ Qxr Qb36 QiD Qb38 QaA QaR QcW QbG QdN Qi1 Qar QrN Qtc QiC Qyk QfP Qcr Qbs Qf3 Qcl QaO Qbp Qad QJ Qaz QaC QY Qlz QiK QrW QaL Qcc QgE QZ Qby QaV Qaj Qa7 QQ Qab Qam Qae Qdu Qb39 QiI Qaq QbR.
Open Scope N_scope.

Definition Yir pl bo a:=YgS pl bo a \/YB bo 72 a.

Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(YkF bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).

Definition Yep8(s:state 64 F)msg ptr tx log buf dir floor fence first:=
Ya s(strlit "msg")msg/\Ypq s msg/\Yj s msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
system_builder_geometry s bs tx arr buf floor/\
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
YaU s bs tx msg fence first(regions tx log buf fence first) /\
Yf7 s bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Definition wrapper_packet_origin p(en:state 64 F)msg packet:=
exists site ls ret,let entry:=set_locals ls(dec_clock site)in
reached QG.entry_call start YcS site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord packet)),ret) /\lower<=clock ret/\
Ya entry(strlit "msg")msg/\Yo entry packet/\reached Ybf entry p en.







Definition Yep9(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin Ych en msg packet ->reached QG.entry_call start Ych en ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid/\forall a,watch a ->memory mid a=memory en a.




Definition YepA(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached Ybf entry YdI route ->registered route ->registered last/\forall a,watch a ->memory last a=memory route a.




Theorem YepB(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):
let s:=set_locals ls(dec_clock site)in
mapped start ->reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
Ya s(strlit "msg")msg ->Ypq s msg ->Yj s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yo s packet ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->Yep9 s msg tx log buf dir floor fence first owns watch) ->
YepA s msg tx log buf dir floor fence first owns watch ->
exists stop,Y7 ret bs tx msg fence first(Yah owns packet stop) /\
Yl8 ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process Create.
assert(Visit:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybf s p en ->wrapper_packet_origin p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(Yep7 s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Layout&Keys&Init).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)
End ltac:(lia)Msg Target Out Room Span Before Layout Keys To Init)as(Last&Keep).
destruct(Yf9 last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr&Scan).
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yl ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(Yep6 s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)
as(en&mid&frame&stop&To&Body&Msg&Room&Span&Layout&Keys&Init&Finish).
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop
(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End&Keep).
destruct(Finish End)as((Returned&Scan) &Tail).
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.












End Wrapper.
End Qh4.

Module Q91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXx Qbh QZ QaF Qac Qaa Qae QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP Yi(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.




Import QnK QeH QfH QaR Qad QcR Qh4 QfP Qaq.
End Q91.

Module QNR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Theorem YZr {F} root(start:state 64 F) (P:state 64 F->Prop)leaf allow p:
mapped start ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->YdW root start P q) ->
(forall site f args,allow f=true ->YN site f args ->YcE root start P site f args) ->
YeR leaf allow p=true ->YdW root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun s:state 64 F=>exists u,mapped u/\P u/\Yy s=Yy u/\memaddrs s=memaddrs u/\be s=be u).
assert(Get:forall s,Live s ->P s)by(intros s(u&Mu&Pu&E&D&B);exact(Move u s Mu E D B Pu)).
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:YdW root start Live p).
{ refine(YdDT root start Live _ leaf _ allow _ M p Check).
- intros x y E D B(u&Mu&Pu&H&A&O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros q Ok x r y At L Run Flow;apply(Pack y(YQ _ _ _ _ Run(path_mapped _ _ _ _ M At))).
exact(Leaves q Ok x r y At(Get x L)Run Flow).
- intros site f args Ok Here x body ls rt r y At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack y(YQ _ _ _ _ Run(Mx:mapped(set_locals ls(dec_clock x))))).
exact(Calls site f args Ok Here x body ls rt r y At(Get x L)Enter Run Flow). }
intros x r y At Px Run Flow;apply Get;exact(Plan x r y At(Pack x(path_mapped _ _ _ _ M At)Px)Run Flow).
Qed.
End QNR.

Module Qb3A.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qa0b Qwl QaWG QlW QaP.

Definition YepC(a1 a2:exp 64):prog 64:=panLang.Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")[a1;a2].
Definition YepD g1 rest1 g2 er ea:prog 64:=
If g1(Seq(YepC(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))rest1)
(If g2(YepC(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea)).
Example after_tx_alloc_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 e2 sh3 e3 g1 rest1 g2 er ea st3a st3b eg ega,Y0v=
Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1
(Dec(strlit "t")sh2 e2(Dec(strlit "nfields")sh3 e3
(Seq(YepD g1 rest1 g2 er ea)
(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbD0))))))))
/\QaP.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true/\QaP.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true
/\QaP.framed(strlit "top")rest1=true
/\arena_check decoder_arenas(panLang.Call mr(strlit "memzero")ma)=true/\arena_check decoder_arenas(YepD g1 rest1 g2 er ea)=true
/\call_global_check heap_key(enabled YbCx)(panLang.Call mr(strlit "memzero")ma)=true
/\call_global_check heap_key(enabled YbCx)(YepD g1 rest1 g2 er ea)=true.
Proof. do 21 eexists;split;[reflexivity|vm_compute;repeat split]. Qed.
Example rlp_decoder_shape:exists er ea sh e,YAp=
Seq(If(Cmp asm.Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))(Raise er ea)panLang.Skip)(Dec(strlit "b0")sh e YbCz).
Proof. do 4 eexists;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_dec {F}mk target(u:state 64 F)k sh e b s:caller_path mk target u(Dec k sh e b)s ->mk(Dec k sh e b)=false ->
exists v,eval s e=Some v/\caller_path mk target u b(set_var k v s).
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma YUS {F}mk target(u s:state 64 F):caller_path mk target u target s ->mk target=true ->u=s.
Proof. intros P Mk;inversion P;subst;congruence. Qed.

Lemma YepE {F}(s t:state 64 F)a1 a2 st rm:
mapped s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->evaluate(YepC a1 a2,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAr st rm v.
Proof.
intros M E1 E2 E;destruct(Ydii _ _ _ _ _ E)as(b&ls&rt&v&z& (vs&A&L&_) &Run& ->).
cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as<-.
rewrite(proj1 M)in L.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YaAt st rm b ls rt(dec_clock s)z v M L Run)].
Qed.

Lemma YepF {F}(s t:state 64 F)src n g1 rest1 g2 er ea:
mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->QaP.framed(strlit "top")rest1=true ->
evaluate(YepD g1 rest1 g2 er ea,s)=(None,t) ->
exists st rm v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAr st rm v/\
((st=src+n2w 1/\rm=n-n2w 1)%w \/(st=src/\rm=n)).
Proof.
intros M Ps Ls Fr E;unfold YepD in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g1)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya4 _ _ _ _ E)as(u&C&R).
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
destruct(YepE s u _ _ _ _ M E1 E2 C)as(v&Tv&Fv).
exists(src+n2w 1)%w,(n-n2w 1)%w,v;split;[rewrite(QaP.Ybk _ rest1 Fr _ _ _ R Logic.I);exact Tv|split;[exact Fv|left;split;reflexivity]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g2)as[[[w2]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w2=n2w 0))).
+destruct(YepE s t(Var Local(strlit "p"))(Var Local(strlit "len"))src n M Ps Ls E)as(v&Tv&Fv).
exists src,n,v;split;[exact Tv|split;[exact Fv|right;split;reflexivity]].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s ea);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.

Example tx_alloc_keys:prefix_target(Yfe "tx")[strlit "p";strlit "len"]YAp=Some(DecCall(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]Y0v).
Proof. reflexivity. Qed.
Example tx_alloc_heap:call_global_check heap_key(enabled YbCx)(before_mark(Yfe "tx")YAp)=true.
Proof. vm_compute;reflexivity. Qed.
Example slices_marked:Yfe "lst" YbD0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YepG {F}(s:state 64 F)arr c lo hi lo' hi':
YuF s arr c lo hi ->lo'<=lo ->hi<=hi' ->YuF s arr c lo' hi'.
Proof. intros D L H j J;destruct(D j J)as(p&m&Dd&A&B&C);exists p,m;split;[exact Dd|lia]. Qed.
Lemma guard_skip {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.

 
End Qb3A.

Module Qb3B.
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP QdN Qa1C Qiw Qch QQt Qa5o Qdd Qfu QaP.
Import alignment.
Import list.
Import QaXP QoO QbD Qdd Qb3A.
Local Opaque evaluate.

Definition narrow(x:varname):bool:=existsb(fun n=>bool_decide(n=x))[strlit "v";strlit "w";strlit "data"].
Definition small(x:varname)(sh:shape):bool:=negb(narrow x) || (panProps.is_wf_shape_nil sh&& (size_of_shape sh<=? 24)).
Lemma YepH:forallb(YcLt small)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YepI {F} name sh e p(s t:state 64 F):
evaluate(Dec name sh e p,s)=(None,t) ->
exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(None,u) /\t=YcQ s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:B;[|discriminate]. apply bool_decide_spec in B. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists v,u;auto.
Qed.
Lemma YepJ {F} name sh f es p(s t:state 64 F):
evaluate(DecCall name sh f es p,s)=(None,t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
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

Lemma YepK(ws:list(word_lab 64))addr m m':
mem_stores addr ws ordinaryDomain m=Some m' ->forall a,w2n addr+8*list.LENGTH ws<=w2n a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m E a Above;cbn[mem_stores]in E.
- injection E as<-;reflexivity.
- unfold mem_store in E;destruct(classical_dec(pred_set.IN addr ordinaryDomain))as[inside|];[|discriminate].
destruct(YB5 _ inside)as[_ room];change(w2n addr+8<=33806089704)in room.
cbn[list.LENGTH]in Above.
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8).
{ unfold word_add;rewrite w2n_n2w;change(w2n(byte.bytes_in_word:word 64))with 8;rewrite N.mod_small;[lia|change(w2n addr+8<18446744073709551616);lia]. }
rewrite(IH _ _ E a ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Lemma YepL {F}(s t:state 64 F)e value addr v:
mapped s ->eval s e=Some(ValWord addr) ->eval s value=Some v ->evaluate(Store e value,s)=(None,t) ->
globals t=globals s/\forall a,w2n addr+8*list.LENGTH(flatten v)<=w2n a ->memory t a=memory s a.
Proof.
intros M A V E;split;[exact(proj2(Ybj _ _ _ _ E))|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E.
cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection E as<-|discriminate];exact(YepK _ _ _ _ W).
Qed.

Lemma Y0g {F}(s t:state 64 F)e value:evaluate(Store e value,s)=(None,t) ->exists v,eval s value=Some v.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[a]| |]|];try discriminate E;destruct(eval s value)as[v|];[eauto|discriminate E].
Qed.
Definition YepM {F}(pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,
mapped s ->YtJ small s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s tx_key tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->
YaL t hp fp sp/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.

Lemma YepN {F} p:Ylx no_reads p=true ->@YepM F p.
Proof.
intros Q s t tx hp fp sp M W P O T Room E;pose proof(Yf5 _(@Yg5 F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaL;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma YepO{A}(l m:list A):list.LENGTH(l++m)=list.LENGTH l+list.LENGTH m.
Proof. induction l as[|x l IH];cbn[list.LENGTH app];[reflexivity|rewrite IH;lia]. Qed.
Lemma YepP(vs:list(panSem.v 64))(x:panSem.v 64):In x vs ->list.LENGTH(flatten x)<=list.LENGTH(flatten(RStruct vs)).
Proof.
induction vs as[|y vs IH];intros I;[destruct I|];cbn[flatten list.MAP]in*;cbn[List.concat];rewrite YepO.
destruct I as[<-|I];[lia|specialize(IH I);lia].
Qed.
Lemma YepQ {F}(s:state 64 F)x(v:panSem.v 64):YtJ small s ->narrow x=true ->FLOOKUP(locals s)x=Some v ->list.LENGTH(flatten v)<=24.
Proof.
intros W N X;pose proof(W x v X)as Sm;unfold small in Sm;rewrite N in Sm;cbn[negb orb]in Sm.
apply andb_true_iff in Sm as(Wf&Sz);apply N.leb_le in Sz;rewrite(length_flatten_eq_size_of_shape v Wf);exact Sz.
Qed.
Lemma YepR {F} off x:off+192<=400 ->narrow x=true ->
@YepM F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(Var Local x)).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y0g _ _ _ _ E)as(v&X);change(FLOOKUP(locals s)x=Some v)in X.
destruct(YepL s t _(Var Local x)(tx+n2w off)%w v M(Ybd _ _ _ _ T)X E)as(G&Keep).
pose proof(YepQ s x v W Nx X)as Len.
split;[unfold YaL;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YepS {F} off x i:off+192<=400 ->narrow x=true ->
@YepM F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(RField i(Var Local x))).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y0g _ _ _ _ E)as(c&V).
pose proof V as V';cbn[eval]in V';destruct(FLOOKUP(locals s)x)as[d|]eqn:X;[|discriminate V'].
destruct d as[w0|vs|nm fl];try discriminate V'.
destruct(i<?list.LENGTH vs)eqn:Li in V';[injection V' as<-|discriminate V'].
apply N.ltb_lt in Li.
pose proof(YepQ s x _ W Nx X)as Len.
assert(LL:N.of_nat(length vs)=list.LENGTH vs)by(clear;induction vs as[|y vs IH];cbn[length list.LENGTH];[reflexivity|rewrite<-IH;lia]).
assert(Ln:(N.to_nat i<length vs)%nat)by lia.
assert(Cl:list.LENGTH(flatten(EL i vs))<=24).
{ rewrite EL_nth by exact Li;pose proof(YepP vs _(nth_In vs ARB Ln))as Q;lia. }
destruct(YepL s t _ _(tx+n2w off)%w _ M(Ybd _ _ _ _ T)V E)as(G&Keep).
split;[unfold YaL;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YepT {F} p q:QaP.framed tx_key p=true ->decls_good small p=true ->
@YepM F p ->@YepM F q ->@YepM F(Seq p q).
Proof.
intros K D L R s t tx hp fp sp M W P O T Room E;destruct(Ya4 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M W P O T Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(QaP.Ybk _ _ K _ _ _ Part Logic.I);exact T).
pose proof(YcM1 small YepH(p,s)(proj1 M)D W _ _ Part)as Wu.
destruct(R _ _ _ _ _ _(YQ _ _ _ _ Part M)Wu Pu O Tu Room End)as(Pt&Ct).
split;[exact Pt|intros a L1 L2;rewrite(Ct a L1 L2);apply Cu;assumption].
Qed.
Lemma YepU {F} e p q:@YepM F p ->@YepM F q ->@YepM F(If e p q).
Proof.
intros L R s t tx hp fp sp M W P O T Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M W P O T Room E)|apply(R _ _ _ _ _ _ M W P O T Room E)].
Qed.
Lemma field_decl {F} key sh e p:key<>tx_key ->small key sh=true ->@YepM F p ->@YepM F(Dec key sh e p).
Proof.
intros Ne Sk IH s t tx hp fp sp M W P O T Room E;destruct(YepI _ _ _ _ _ _ E)as(v&u&_&Sh&Run& ->).
assert(Wv:YtJ small(set_var key v s))by(apply(YcLw small _ key v W);rewrite<-Sh;exact Sk).
apply(IH(set_var key v s)u tx hp fp sp M Wv P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact Room|exact Run].
Qed.
Lemma YepV {F} key f args:@frame_call F f ->@YepM F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M W P O T Room E;destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrC.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a L1 L2;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Lemma YepW {F} key shape f args q:key<>tx_key ->small key shape=true ->@frame_call F f ->@YepM F q ->
@YepM F(DecCall key shape f args q).
Proof.
intros Ne Sk Callee IH s t tx hp fp sp M W P O T Room E.
destruct(YepJ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Sh&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrC.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Wb:YtJ small bound)by(apply(YcLw small _ key val W);rewrite Sh;exact Sk).
destruct(IH bound last tx hp fp sp Mm Wb Q O Tb Room Body)as(Pt&Clean).
split;[exact Pt|intros a L1 L2;change(memory last a=memory s a);rewrite(Clean a L1 L2);apply Below;destruct O as(_&H&H' &_);lia].
Qed.

Theorem YepX {F}:@YepM F(before_mark YbCB YL1).
Proof.
cbv[YL1 YbD0 Y0v YbCy YbCz prefix_target Yfe YbCB YAp Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply YepN;reflexivity|apply YepR;[vm_compute;congruence|reflexivity]|
apply YepS;[vm_compute;congruence|reflexivity]|
apply YepT;[reflexivity|vm_compute;reflexivity| |]|apply YepU|apply field_decl;[discriminate|vm_compute;reflexivity|]|
apply YepV;first[exact(@YcrW F)|exact(@YcrV F)|exact(@YbBQ F)|exact(@YcrX F)]|
apply YepW;[discriminate|vm_compute;reflexivity|exact(@YcrY F)|]].
Qed.
End Qb3B.

Module Qb3C.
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
Import QtT QN QT QJ Qaf QQ Qam Qab Qaa Qac Qaw Qbq QaU QdW Qb0F QaO Qao Qae Qad Qjd QbR Q1P QdI Qa0 Qah QU QZ QaN Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YepY {F}(s t:state 64 F)r:
mapped s ->evaluate(Yy3,s)=(r,t) ->YaW r ->
exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "daddr")val(set_locals(locals s)z)in
child_run Yy3 s YbeO mid/\
evaluate(YbeO,mid)=(r,last) /\Yl t=Yl last.
Proof.
intros M E Flow;unfold Yy3 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(YbeO,_))as[o last]eqn:Rest in E;injection E as<- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply continuation_run;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as<- <-;destruct(YcF s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma YepZ {F}(s t:state 64 F)r:
mapped s ->evaluate(YbeO,s)=(r,t) ->YaW r ->
exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")YbeL b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yl mid=Yl z/\
evaluate(YbeM,s)=(None,mid) /\evaluate(Ykm,mid)=(r,t).
Proof.
intros M E Flow;unfold YbeO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YbeM,s))as[o mid]eqn:C in E.
assert(Out:YaW o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
pose proof C as Run;unfold YbeM in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")YbeL b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];injection Run as<- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as<- <-;destruct(YcF s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Import Qabw Qbc.
Theorem Yepa {F}(s t:state 64 F)hp r:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yy3,s)=(r,t) ->YaW r ->
exists mid last,reached Yy3 s Ykm mid/\Ya mid(strlit "daddr")hp/\
evaluate(Ykm,mid)=(r,last) /\Yl t=Yl last/\
Yo mid(Yab hp(n2w 24)) /\w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yz/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s/\be mid=be s/\YdH s mid(w2n hp)20.
Proof.
intros M H Max Eval Flow.
destruct(YepY s t r M Eval Flow)as(b&ls&rt&val&z&last&En&Alloc&Edge&Tail&End).
destruct(Y8U s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
set(entry:=set_var(strlit "daddr")(ValWord hp)(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Me.
destruct(YepZ entry last r Me Tail Flow)as(p&loc&sh&v&fin&mid&Call&Copy&Fr&Copied&Rest).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Call as(vs&A&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
pose proof(YNx(set_locals loc(dec_clock entry))fin _(proj1 Me)Copy)as G.
assert(Gl:globals mid=globals z)by(exact(eq_trans(f_equal(@globals _ _)Fr)G)).
pose proof(evaluate_invariants _ _ _ _ Copy)as(D&_&B&_).
assert(Reached:reached Yy3 s Ykm mid)by(eapply reached_child;[exact Path|exact(seq_right_run _ _ _ _ Copied)]).
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Dst:Ya entry(strlit "daddr")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Named:Ya mid(strlit "daddr")hp)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Copied));exact Dst).
exists mid,last;split;[exact Reached|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yo;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[exact(eq_trans(f_equal(@memaddrs _ _)Fr)(eq_trans D Dom))|split;[exact(eq_trans(f_equal(@be _ _)Fr)(eq_trans B Byte))|]]].
destruct(Yd8I entry mid hp Me Dst ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copied)as(_&_&Around).
intros a Away;rewrite(Around a Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qb3C.

Module Qb3D.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbw QDT Qag QJ Qaf Qao QN QT Qds Qip QQ QG Qaa Qac Qab QQb.
Fixpoint site_invariant_check(leaf:prog 64->bool)(callee:prog 64->funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>site_invariant_check leaf callee a&&site_invariant_check leaf callee b
|While _ b=>ordinary_with_bytes b&&site_invariant_check leaf callee b
|Dec _ _ _ b=>site_invariant_check leaf callee b
|DecCall _ _ f _ b=>callee p f&&site_invariant_check leaf callee b
|Call(Some(dst,None))f _=>local_destination dst&&callee p f
|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yy t=Yy s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Hypothesis leaves:forall p,leaf p=true ->YdW root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YN p f args ->YcE root start P p f args.
Theorem Yepb p:site_invariant_check leaf callee p=true ->YdW root start P p.
Proof.
induction p;cbn[site_invariant_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YbMd;[exact same|auto].
- rewrite andb_true_iff;intros(A&B);apply YbMb;auto.
- rewrite andb_true_iff;intros(A&B);apply YbMc;auto.
- rewrite andb_true_iff;intros(K&B);apply YbMi;[exact same|exact K|auto].
- lazymatch goal with|-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L&K);apply YbMf;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q);apply YbMe;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.

Theorem Yepc {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow p:
mapped start ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->YdW root start P q) ->
(forall site f args,allow site f=true ->YN site f args ->YcE root start P site f args) ->
site_invariant_check leaf allow p=true ->YdW root start P p.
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
assert(Run:YdW root start Live p).
{ refine(Yepb root start Live Same _ _ _ _ p Check).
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
apply(Move u t Mu G);[rewrite Du,(proj2 M),(proj2(YQ _ _ _ _ E Mx));reflexivity|
rewrite Bu;exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At))|exact Pu].
Qed.
End Qb3D.

Module QxU.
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
Import Qgj QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qe8 QaU Qbq Qdb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yku field:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")(Ym2 field).
Definition Yepd field(q:prog 64):bool:=match q with
|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "htab_set") &&Y9P field args
|_=>false end.
Definition Yepe q:=existsb(fun field=>Yepd field q)[Ysi;block_reads;transaction_code;warm_addresses].
Lemma Y9h q:Yepe q=true ->exists field,q=Yku field.
Proof.
intros Pass;apply existsb_exists in Pass as(field&_&P);exists field.
unfold Yepd in P;repeat match type of P with context[match ?v with _=>_ end]=>destruct v;try discriminate P end.
apply andb_true_iff in P as(Fn&Args);apply bool_decide_spec in Fn;apply YcNX in Args;subst;reflexivity.
Qed.
Lemma YQe {F} tab(s t:state 64 F)r:
code s=Yi ->evaluate(Yku tab,s)=(r,t) ->YaW r ->
exists p ls rt rv z,QJ.entry_call s(strlit "htab_set")(Ym2 tab)p ls rt/\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\t=set_locals(locals s)z.
Proof.
intros C E Flow.
assert(Norm:normal_or_return r).
{ destruct r as[[| | | |v|tag v|]|];try contradiction;try exact I.
change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yjw(Yku tab,s)C ltac:(destruct tab;vm_compute;reflexivity)_ _ E v eq_refl). }
destruct(YbC _ _ _ _ _ E Norm)as(vs&p&ls&rt&rv&z&A&L&B& -> &End).
exists p,ls,rt,rv,z;split;[exists vs;split;[exact A|split;[exact L|exact(YkC _ _ _ _ E)]]|auto].
Qed.
End QxU.

Module QzG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbp QY QZ.
Open Scope N_scope.

Definition YrF {F}(s:state 64 F)(msg bs:word 64):=
exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\
Yj s msg 24=Word ptr/\Yj s msg 32=Word ptr.

Lemma Yepf {F}(s t:state 64 F)msg bs hp stop:
YrF s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->
YrF t msg bs.
Proof.
intros(ptr&Lo&Hi&A&B)Frame Room;exists ptr;split;[exact Lo|split;[exact Hi|]].
unfold Yj in*;split;rewrite(table_older_words _ _ _ _ Frame);
try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QzG.

Module Qb3E.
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
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qe8 QaU Qbq Qdb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgj QxU Q0d QMt Qeb QbE QbH QaNb Q5k Qaa QU Qam Qah ProtectedGlobal Qa3 Qbf.
Import Qbl Qky QbD QEg Qbv Qc0 QzG Qf8 QL8 Qaab QAo QwX QaAA Qax QUx QaP Qbx QZ QaK QY QjH QE7 QaF.
Definition YX6(q:prog 64):=match q with
|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "recipient") &&
(bool_decide(name=strlit "is_account_alive") ||bool_decide(name=strlit "ext_code_of"))
|_=>false end.
Definition Yepg:=DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd3x]
(Seq(If Yd44 Yd43 panLang.Skip)YGe).
Example recipient_reads_scoped:
forallb(YaG YX6 Yn3)(functions guestAst)=true/\
scoped_slot(strlit "recipient")YX6 Yn3 Yepg=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yeph {F}(en u:state 64 F)ev msg bs q f args:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->YrF en msg bs ->
reached YaI en q u ->YN q f args ->YX6 q=true ->
exists ptr,Ya u(strlit "recipient")ptr/\sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs.
Proof.
intros C Ev D Link(ptr&Low&High&Target&Dest)Visit Here Mark.
rewrite dispatch_reads_message in Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- &_)|(p&t&First&Tail)];[contradiction|].
inversion First;subst;pose proof(YeI en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _|- _=>rewrite Read in E;injection E as<- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(Zero:forall w,eval s YK3=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal YZt(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZt)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIq s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yj en msg 24=Word v)in T;rewrite Target in T;injection T as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0055.QL8.Yd45 _ _ _ _ _ _ _ _ Zero Here Tail)as(R1&_).
destruct(Ya2 _ _ _ _ R1)as[(<- &_)|(b&cur&Bind&R2)];[contradiction|].
inversion Bind;subst.
lazymatch goal with Sh:One=shape_of ?x,E:eval _ Yd41=Some ?x|- _=>
destruct(Ye9 x(eq_sym Sh))as(w& ->);destruct(YIq s _ 32 w E)as(m&Word' &Cell)end.
unfold Ya in M,Word';rewrite M in Word';injection Word' as<-.
change(Yj en msg 32=Word w)in Cell;rewrite Dest in Cell;injection Cell as<-.
exists ptr;split;[|auto];unfold Ya.
rewrite(YbQg(strlit "recipient")YX6 Yn3(proj1 recipient_reads_scoped)
Yepg(proj2 recipient_reads_scoped) (set_var(strlit "recipient")(ValWord ptr)s)u q C R2 Mark).
apply YaS.
Qed.
End Qb3E.

Module Qb3F.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaP Qax.
Local Opaque Yi evaluate.

Import words.
Import extra.
Import Qvn QxU Qgj Qf8 QbJ QU QFJ QQ QG QbE Qam.
Local Abbreviation addr:=(strlit "addr").
Definition read_mark q:=Yepd Qgj.Ysi q||Yepd block_reads q.
Definition read_helpers:=map strlit["ext_code_of";"is_account_alive";"get_account";"get_account_optional";
"get_pre_state_account";"get_pre_state_account_optional";"record_pre_state_read";"account_has_storage";"account_deployable"].
Definition Yepi f:=existsb(fun k=>bool_decide(k=f))read_helpers.
Definition Yepj f:=(Yn3 f||Ycwc f) &&negb(Yepi f).
Definition Yepk(args:list(exp 64)):=match args with
|[Var Local k]=>bool_decide(k=addr) |_=>false end.
Definition Yepl f args:=Yepj f|| (Yepi f&&Yepk args).
Fixpoint read_path_check(p:prog 64) :=
match p with
|Dec name _ _ q=>negb(bool_decide(name=addr)) &&read_path_check q
|Seq a b=>framed addr a&&read_path_check a&&read_path_check b
|If _ a b=>read_path_check a&&read_path_check b
|While _ b=>framed addr b&&read_path_check b
|DecCall name _ f args q=>negb(bool_decide(name=addr)) &&Yepl f args&&read_path_check q
|Call(Some(_,Some _))_ _=>false
|Call _ f args=>Yepl f args
|_=>true end.

Example read_helpers_closed:forallb(YaG read_mark Yepj)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition Yepm f:=match FLOOKUP Yi f with
|Some([(key,One)],(p,sh))=>bool_decide(key=addr) &&read_path_check p
|_=>false end.
Example read_helpers_checked:forallb Yepm read_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yepn f:Yepi f=true ->exists p sh,
FLOOKUP Yi f=Some([(addr,One)],(p,sh)) /\read_path_check p=true.
Proof.
intros Name;unfold Yepi in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof read_helpers_checked as All;rewrite forallb_forall in All;specialize(All f In).
unfold Yepm in All.
destruct(FLOOKUP Yi f)as[[params[p sh]]|];try discriminate All.
destruct params as[|[key shape]rest];try discriminate All;destruct rest;destruct shape;try discriminate All.
apply andb_true_iff in All as[Eq Check];apply bool_decide_spec in Eq;subst key;eauto.
Qed.
Lemma Yepo {F}(x:state 64 F)f body ls rt w key:
code x=Yi ->Ya x key w ->Yepi f=true ->
QJ.entry_call x f[Var Local key]body ls rt ->
read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name(vs&A&L&Tick).
destruct(Yepn f Name)as(p&sh&Fn&Check).
cbn[extra.OPT_MMAP eval]in A;rewrite Word in A;injection A as<-.
rewrite C in L;destruct(Yd1 f addr _ body ls rt p sh Fn L)as(v&E&Local& ->).
injection E as<-;exact(conj Check Local).
Qed.
Lemma Yepp {F}(x:state 64 F)f args body ls rt w:
code x=Yi ->Ya x addr w ->Yepi f=true ->Yepk args=true ->
QJ.entry_call x f args body ls rt ->
read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name Arg;destruct args as[|e rest];[discriminate Arg|].
destruct e;try discriminate Arg.
cbn[Yepk]in Arg;match type of Arg with context[match ?where_ with _=>_ end]=>destruct where_;try discriminate Arg end.
destruct rest;try discriminate Arg.
apply bool_decide_spec in Arg;subst;exact(Yepo x f body ls rt w addr C Word Name).
Qed.
Lemma Yepq {F}(x:state 64 F)f args body ls rt w:
code x=Yi ->Ya x addr w ->Yepl f args=true ->
QJ.entry_call x f args body ls rt ->
excludes_site read_mark Yepj body=true \/(read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w).
Proof.
intros C Name E En;apply orb_true_iff in E as[Out|Known].
- left;exact(Yeq _ _ read_helpers_closed _ _ _ _ _ _ C En Out).
- apply andb_true_iff in Known as[H A];right;exact(Yepp x f args body ls rt w C Name H A En).
Qed.
Theorem Yepr {F} root(start:state 64 F)w:
code start=Yi ->read_path_check root=true ->Ya start addr w ->
forall target s,reached root start target s ->read_mark target=true ->Ya s addr w.
Proof.
intros Code Checked Named target s Reach Observe.
assert(Path:excludes_site read_mark Yepj target=true \/
(read_path_check target=true/\Ya s addr w)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YP _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YC7 _ _ read_helpers_closed _ _ _ _ C Step Closed)|].
destruct Step;cbn[read_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. unfold Ya in*;rewrite(Ybk _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- destruct kind as[[dst[handler|]]|];[discriminate Check| |];eapply Yepq;eauto.
- eapply Yepq;[exact C|exact Bound| |eassumption];tauto.
- right;split;[tauto|exact Bound].
- right;split;[cbn[read_path_check];apply andb_true_iff;tauto|].
unfold Ya in*;rewrite(Ybk _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaT _ _ read_helpers_closed target s target s(YP _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.

Example deploy_read_path:read_path_check(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb3F.

Module Qb3G.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qam QtT Qb3F QJ Qaf QxU Qgj QaAA Qax QN QT QbG QdA QacF Qf8 Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yeps(q:prog 64):=match q with
|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "daddr") &&bool_decide(name=strlit "ext_code_of")
|_=>false end.
Example delegated_key_call_check:
forallb(YaG Yeps Yn3)(functions guestAst)=true/\
scoped_slot(strlit "daddr")Yeps Yn3 Ykm=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yept {F}(copied u:state 64 F)q key:
code copied=Yi ->Ya copied(strlit "daddr")key ->
reached Ykm copied q u ->Yeps q=true ->Ya u(strlit "daddr")key.
Proof.
intros C Word At Mark;unfold Ya.
rewrite(YbQg(strlit "daddr")Yeps Yn3(proj1 delegated_key_call_check)
Ykm(proj2 delegated_key_call_check)copied u q C At Mark);exact Word.
Qed.

Theorem Yepu {F}(copied u a:state 64 F)q body ls rt tab key top owns:
code copied=Yi ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n top ->
reached Ykm copied q u ->Yeps q=true ->
QJ.entry_call u(strlit "ext_code_of")[Var Local(strlit "daddr")]body ls rt ->
reached body(set_locals ls(dec_clock u))(Yku tab)a ->
(tab=Ysi \/tab=block_reads) ->
Ya a(strlit "addr")key/\Yb5 20(Yah owns key top)key.
Proof.
intros C D Al Fit At Mark En It Cases.
pose proof(Yept copied u q key C D At Mark)as Word.
pose proof(YP _ _ C _ _ At)as Cu.
destruct(Yepo u(strlit "ext_code_of")body ls rt key(strlit "daddr")Cu Word eq_refl En)as(Check&Bind).
split.
- apply(Yepr body(set_locals ls(dec_clock u))key Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
- split;[pose proof(w2n_lt top);lia|exact(YrN key top owns Al Fit)].
Qed.
End Qb3G.

Module QGY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXx Qbh QZ QaF Qac Qaa Qae QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q91 QNR QnK QeH QfH QaR Qh4 QfP Qaq Qf8 QAN Qrq QUx Qb3B QcR QdW Qb0F Qjd QbR Qg7 Qa3 Qad QbA Qbb QI3 QI9 QtT Qb3C.
Definition Yepv p:=Ylh p|| (YVT p||Y2L p).
Definition Yepw f:=YbRH f||bool_decide(f=strlit "alloc") ||arithmetic_reader 8 f.
Definition outside_copy f:=Yepw f&&negb(bool_decide(f=strlit "memcpy")).
Definition copy_leaf(p:prog 64):=YUv p&&bool_decide(p=Yy3).



Definition dispatch_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Definition Yepx p:=forallb(fun key=>call_global_check key(preserves_key key 4)p)(strlit "heap_ptr"::dispatch_names).
Example fee_names_checked:Yepx(Yh guestFn_charge_gas)=true/\Yepx(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Yepy {F}(x z:state 64 F)f args body ls rt r:
code x=Yi ->YoY f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->forall key,List.In key(strlit "heap_ptr"::dispatch_names) ->
FLOOKUP(globals z)key=FLOOKUP(globals x)key.
Proof.
intros C Fee(vs&Args&Lookup&Tick)Run key I.
assert(Check:Yepx body=true).
{ unfold YoY in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- pose proof(Yai x _ _ _ _ _ _ _ _ C(eq_refl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))Lookup)as ->;exact(proj1 fee_names_checked).
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;exact(proj2 fee_names_checked). }
unfold Yepx in Check;rewrite forallb_forall in Check.
exact(YbG key _(Ybx key 4)body(Check key I)(set_locals ls(dec_clock x))z r C Run).
Qed.

Import Qb3D Qb3E Qb3G.
Definition Yepz(q:prog 64):=match q with
|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition Yeq0(q:prog 64):=match q with
|Call _ name[Var Local k]=>bool_decide(name=strlit "warm_address") &&bool_decide(k=strlit "daddr")
|_=>false end.
Definition Y0Q q f:=negb(YxH f) ||bool_decide(f=strlit "compute_jumpdests") ||
YX6 q||Yepz q.
Definition YMg q f:=negb(YxH f) ||Yeps q||Yeq0 q.
Example dispatch_phase_plans:
site_invariant_check(fun q=>copy_leaf q||Yepv q)(fun q f=>outside_copy f&&Y0Q q f)YaI=true/\
site_invariant_check(fun q=>false||Yepv q)(fun q f=>outside_copy f&&YMg q f)Ykm=true.
Proof.
vm_compute;split;try reflexivity.
match goal with|-context[?d(?left= ?right)]=>destruct(d(left=right));[reflexivity|congruence]end.
Qed.







Import Qbc QiD QbG.
End QGY.

Module Qb3H.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QbG QcJ QiC.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=
(Y7 s bs tx msg fence first owns/\
YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>if warm then Ycw parts records zones packet bytes/\YAC s h parts records zones msg
else Ycw parts records zones packet bytes)).

Theorem Yeq1(warm:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_by_mode warm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_by_mode warm t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros OldPrefix M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Extra&IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Away).
destruct(YcA s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcM t top dir parts records zones).
{ eapply(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(YuU s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(Ync s hp dir parts records zones Dir b k Piece)as(_&_&End);apply Keep;lia. }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Yda s hp index b k Ready S).
destruct Ready as(Base&W&Wide&Live);pose proof(Yha s hp _ _ _ _ Live Base Wide b k S)as(_&_&End);apply Keep;lia. }
assert(ExtraT:(if warm then Ycw parts records zones packet bytes/\YAC t top parts records zones msg
else Ycw parts records zones packet bytes)).
{ destruct warm;[destruct Extra as(Packet&Heat);split;[exact Packet|]|exact Extra].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(Yeb3 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkD;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.

Qed.





Theorem Yeq2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof. apply(Yeq1 false). Qed.
End Qb3H.

Module Qb3I.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qb35 Qb34 QlS.
Theorem Yeq3 {F}(s t:state 64 F)msg hp(top:word 64)index warm:
Yby s msg ->Yo s hp ->w2n msg+176<=w2n hp ->w2n hp<=w2n top ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
YaB s hp index ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe s hp r) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YB msg 176 a ->memory t a=memory s a) ->
(forall b k a,YZ index b k ->YB b k a ->memory t a=memory s a) ->
(forall r,List.In r warm ->forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->
Yby t msg.
Proof.
intros S Ptr Limit Grow Name Nt Ready Bound Live Dom Byte Msg Ix W.
refine(Yeox s t msg hp top index index warm S Ptr Limit Name Ready(eq_trans Nt Name)_ eq_refl(or_introl eq_refl)Bound _ Live _).
- destruct Ready as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes index)_ Old Grow Fit eq_refl Dom Byte Ix).
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Msg)|exact Bound].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Live r I)as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Old Grow Fit eq_refl Dom Byte(W r I)).
Qed.
End Qb3I.

Module Qb3J.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qb35 Qb34 QlS Qb3I Qa8 QgG.
Theorem Yeq4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n key \/w2n key+52<=w2n a ->memory t a=memory s a) ->Yby t msg.
Proof.
intros owns key((h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More) &
hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable(Before&After)Early Names Dom Byte W.
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
refine(Yeq3 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name ltac:(now rewrite Names)Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L E];apply W;right;lia.
- intros b k a Seg[L E];pose proof(Yda s hp index b k Ready Seg);apply W;right;lia.
- intros r I b k a Seg[L E];apply W;destruct(proj2(proj1 Gr r(in_or_app _ _ _(or_intror I)))key 64 b k Own Seg);[right|left];lia.
Qed.
End Qb3J.

Module Qb3K.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qb35 Qb34 QlS Qb3I.
Theorem Yeq5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)lo:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->Yo s hp ->w2n hp<=w2n top ->lo<=w2n bs ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory t a=memory s a) ->
Yby t msg.
Proof.
intros owns(Rt&h&parts&records&zones&old&fresh&index&Ph&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)S H Grow Low IxLo Before Hi Nt Dom Byte Keep.
destruct Rt as(h0&os&fs&ws&P0&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&More).
unfold Yo in H,Ph,P0;rewrite H in Ph,P0;injection Ph as<-;injection P0 as<-.
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
refine(Yeq3 s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L U];apply Keep;try lia;right;lia.
- intros b k a Seg[L U];pose proof(Yda s hp index b k Ready Seg).
apply Keep;try lia;destruct(Scratch buf 64 b k(conj eq_refl eq_refl)Seg);[right|left];lia.
- intros r I b k a Seg[L U];destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as((Base&W&Wide&Live) &Avoid).
destruct(YcA s hp _ _ _ _ Live Base Wide b k Seg)as(Lb&Min&End).
pose proof(Avoid _ _ _ _ Prefix Seg)as Pos;unfold YU in Pos;change(w2n(n2w 88:word 64))with 88 in Pos.
apply Keep;try lia;destruct(Avoid _ _ _ _ Buf Seg);[right|left];lia.
Qed.
End Qb3K.

Module Qb3L.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty QfH Qb3K.
Theorem Yeq6 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yby en msg ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yby last msg.
Proof.
intros owns D start At Nib lo L F I U P Inv Before HiBuf Stable Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeq5 en last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp lo Inv Stable Hp(N.le_refl _)L I Before HiBuf _ Dom Byte _).
- exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- intros a Low End _;exact(Old a Low End).
Qed.
End Qb3L.

Module Qb3M.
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


Import QcU Qeq Qcz QfW QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq QZ Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qve Qfk QaY QiB QaW QgI QcD Qbg QQv QbX QdP Qbw Qao Qaf Qag Qbu QjD Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN Qam QY QcG Qby QaL QaYP QT1 QeL Qa9 QcB Qh8 Qt1 Qab QQj QwF Qdn Qai.

Import Qcw QeK QzI Qah.
Import Base.
Import QlK QNQ Qcd QcL Qm1 QcB Qcw Qcq QaM Qai QaS Qah Qax Qfz QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qan QdE QaWu QCr Qzs.
Import panLang.

Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
 
Local Transparent evaluate Yi guestAst.










Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yeq7 {F} mark parent(wrapper u:state 64 F)q:
YpH mark parent ->excludes_site(YhU mark(YiZ mark))(fun _=>true)root_read=true ->
mark root_read=false ->collect_sites(YiZ mark)root_read=[] ->code wrapper=Yi ->
reached root_read wrapper q u ->mark q=true ->
exists x,reached root_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Yf8 mark _ _ D P root_read wrapper u q C Good Off At Mark)
as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc5 _ _ _ _ _ C Visit Here)as I.
unfold YeZ in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN2(YiZ mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma Yeq8 {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=YcwY name n seq in
YpH mark seq ->YpH seqmark bind ->
excludes_site(YhU mark(YiZ mark))(fun _=>true)root_read=true ->
excludes_site(YhU seqmark(YiZ seqmark))(fun _=>true)root_read=true ->
mark root_read=false ->seqmark root_read=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaG allocmark QcG.writer_family)(functions guestAst)=true) ->
collect_sites(YiZ mark)root_read=[] ->collect_sites(YiZ seqmark)root_read=[] ->YCI root_read=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yz ->reached root_read wrapper call caller ->
exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yz.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(Yeq7 mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Yeq7 seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yo9 allocmark root_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YP _ _ C _ _ Alloc)as Ce.
unfold bind,YcwY in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yew in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdT st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Theorem Yeq9 {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yz ->reached root_read wrapper YJN caller ->
exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
apply(Yeq8 wrapper caller base YJN hash_tail(strlit "h")32 hash_site YbpF YbpG);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem YeqA {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yz ->reached root_read wrapper YvO caller ->
exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yz.
Proof.
apply(Yeq8 wrapper caller base YvO decode_tail(strlit "a")56 YG5 YcNh YcNi);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.

 
Local Transparent evaluate Yi guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque Yi.


Local Opaque Yi.











Open Scope N_scope.



























Open Scope N_scope.
Local Opaque evaluate Yi guestAst.






Example only_witness_hash_sr:forallb(YaG YbpH Yn3)(functions guestAst)=true/\excludes_site YbpH Yn3 root_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma YeqB {F}(en s:state 64 F)p args:code en=Yi ->reached root_read en p s ->
YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_witness_hash_sr)_ _ _ _ C(proj2 only_witness_hash_sr)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpH ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YeqC {F}(start en:state 64 F)base addr p args initial:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->
Yo en base ->w2n base<=w2n Yz ->w2n addr+8<=w2n base ->
w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->
YcE root_read en(Ymt addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=YiB addr initial).
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
pose proof(YeqB en s p args(YP _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y7D _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ym7 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Yeq9 en s base(YP _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbpL start s YJN M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpD=Some vs)in A;cbn[YbpD extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybml entry t Yc8 Yc7 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YxW,Yij,Yny;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.

 
Local Transparent evaluate Yi guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque Yi.


Local Opaque Yi.











Open Scope N_scope.



























Open Scope N_scope.
Local Opaque evaluate Yi guestAst.






Theorem YeqD {F}(start wrapper s:state 64 F)base p args b ls rt:
code start=Yi ->reached QG.entry_call start root_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->reached root_read wrapper p s ->
YN p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yz.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(Yn _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YG5 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7D _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(YeqA wrapper s base(YP _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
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

Theorem YeqE {F}(start wrapper s:state 64 F)base lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start root_read wrapper ->Yo wrapper base ->w2n base<=w2n Yz ->
reached root_read wrapper YvO s ->lower<=clock s ->
exists hp fp sp,YaL s hp fp sp/\ YbI hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y8 s).
{ refine(YkR YG5 start s YvO lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yo9 YG5 root_read wrapper s YvO(w2n base)decoder_call_allocations(YP _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem YeqF input ctxt s0 k(en last:state 64 _)base a lower result site args initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->
YN site(strlit "decode_account_from_leaf")args ->
YcE root_read en(Ymt a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
destruct(YeqD start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YG5 site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7D _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Ywc _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(YeqE start en u base lower M(Yae _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(Ycwl start u t YvO args b ls rt r a out M(Yae _ _ _ D)All Here Enter(YZg input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Ymt in*;rewrite Cell;exact Prior.
Qed.

 
Local Transparent evaluate Yi guestAst.








Open Scope N_scope.
Local Opaque evaluate Yi.











Definition YeqG f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition YeqH f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check_sr:YeR Ylh(call_frame_check YeqG YeqH 16 16)root_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeqI:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition YeqJ f:=existsb(fun g=>bool_decide(f=g))YeqI.


Definition YeqK {F}(s:state 64 F)(a:word 64):=
(forall p f args,YeqG f=true ->YN p f args ->
YcE root_read s(Ymt a(memory s a))p f args) /\
(forall p st f args b ls rt,reached root_read s p st ->YN p f args ->YeqH f=true ->
QJ.entry_call st f args b ls rt ->YeW b(set_locals ls(dec_clock st))a).
Lemma YDq {F}(s t:state 64 F)a rv:code s=Yi ->YeqK s a ->
evaluate(root_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:YdW root_read s(Ymt a(memory s a))root_read).
{ apply(Yyl root_read s(Ymt a(memory s a)) (YwX a(memory s a))Ylh(call_frame_check YeqG YeqH 16 16));[| |exact witness_row_check_sr].
- intros q Pure u o z Site In E _;apply(YwX a(memory s a)u z);[|exact In].
exact(Ydk _(@Yg5 F)q Pure u z o(YP _ _ C _ _ Site)E).
- intros p f args Good Here;exact(YbpN YeqG YeqH 16 root_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.



 
Local Transparent evaluate Yi guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque Yi.


Local Opaque Yi.











Open Scope N_scope.


















Lemma YeqL {F}(en s:state 64 F)p args:
code en=Yi ->reached root_read en p s ->YN p(strlit "key_to_nibbles")args ->args=YboP.
Proof.
intros C At Here;pose proof(YaT YboQ Yn3(proj1 dispatch_key_arguments)
root_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboQ]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YOy)|_=>false end)=false)in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma YeqM {F}(en s:state 64 F)site args b ls rt buf addr:
code en=Yi ->reached root_read en site s ->YN site(strlit "key_to_nibbles")args ->
QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaH=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(YeqL en s site args C At Here)as ->.
change(FLOOKUP(globals s)YOy=Some(ValWord buf))in Buf.
cbn[YboP extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboO _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key_sr:forallb(Qah.entry_ok YaH YeqJ)(functions guestAst)=true/\keeps_key YaH YeqJ root_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YDG input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read en ->Yo en base ->w2n base<=w2n Yz ->w2n a+8<=w2n base ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YeqK en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YeqG in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(YeqC start en base a p args(memory en a)M(Yae _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(YeqF input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yak YaH YeqJ(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as K.
apply(YeqM en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.



 
Local Transparent evaluate Yi guestAst.










Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")Ynj root_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YeqN input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys root_read en ->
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
{ rewrite(Ykc input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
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
End Qb3M.

Module Qb3N.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qb3M.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key Yqs)(functions guestAst) &&
keeps_key key Yqs after_block_read&&keeps_key key Yqs(Yh guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop):
(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YDq en last x rv C);[|exact Run].
apply(YDG input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yho body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeq1 warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yqs body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
Qed.

Theorem Y4q input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)nib rv(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof. apply(account_witness_mode true after_block_read);now left. Qed.

Theorem YeqO input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intro owns;apply(Y4q input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv owns).
left;left;left;unfold Ybq;right;right;right;right;right;auto.
Qed.
End Qb3N.

Module QTt.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qaz QEj QbV QxE.
Local Transparent Yi.
Import QlK QdE.
Theorem Ylf input ctxt s0 k init en p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas init ->reached Yas init p en ->
FLOOKUP(globals en)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Init At.
assert(C:code start=Yi)by(change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)).
destruct output_workspace_checks as(_&_&_&Closed&Root&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Root Bad Init)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Reach)Stable(Yn _ _ _ _ _ _ Sub At))).
exact(Y20 input ctxt s0 k st D Reach).
Qed.
End QTt.

Module Qb3O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb3L Qb3N Qcw Qsr Qai Qf7 Qgg QOd QcB Qan QdE QTt Quw QQl Qd0 Qawf Qe8 QqE Qkw QBJ Qbq.

Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ybc start pl ->
exists nib,FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Path To))as Later.
destruct(YEf input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Ylf input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma Y2b {F}(en z:state 64 F)r:
code en=Yi ->evaluate(after_block_read,en)=(r,z) ->YaW r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag v|]|];try contradiction.
- now exists v.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yjw(after_block_read,en)C ltac:(vm_compute;reflexivity)_ _ E v eq_refl).
- change(evaluate(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),en)=(None,z))in E.
destruct(YBu _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&b&ls&rt&val&mid&last&_&_&_&_&_&_&Tail&_).
exfalso;exact(YeK5 _ _ _ Tail).
Qed.

Theorem YeqP input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r(owns:word 64->N->Prop):
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby s msg in
(forall b len,Yah base packet stop b len ->owns b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->YaW r ->lower<=clock z ->scan en ->
scan z/\forall a,Yir pl bo a ->memory z a=memory en a.
Proof.
intros base scan Sub D start At Nib NB SB Pbs Bbo Bar Floor Before Buf Pl Bo U P Run Flow Cut(Gr&Ix).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
destruct(Y2b en z r C Run Flow)as[v ->].
split;[split|].
- refine(Y4q input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns _ D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P Gr Run Cut).
apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto.
- refine(Yeq6 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P _ Before Buf Ix Run Cut).
exact(conj(Yd0 en bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- destruct(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&End&Top&_).
intros a A;assert(Bounds:w2n pl<=w2n a/\w2n a+8<=w2n h).
{ destruct A as[L|[Lo Hi]];[|lia];destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
apply(YjQ en z a v C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en z h nib a lower v D At Ptr Max ltac:(lia)Nib);try assumption;lia.
Qed.


Theorem YeqQ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r:
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah(fun b len=>base b len \/(b=bo/\len=Yc6 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->YaW r ->lower<=clock z ->scan en ->
scan z/\forall a,Yir pl bo a ->memory z a=memory en a.
Proof.
intros base owns scan.
apply(YeqP input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r owns).
intros b len[I|I];[left;now left|now right].
Qed.
End Qb3O.

Module Q8Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.

Fixpoint phrase_tree_check(phrase:prog 64->bool)(leaf:funname->bool)(fuel:nat)f:bool:=
if leaf f then true else if arithmetic_reader 8 f then true else match fuel with
|O=>false
|S n=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YeR(fun q=>phrase q||Ylh q) (phrase_tree_check phrase leaf n)body
|None=>false end end.

Theorem YeqR {F} root(start:state 64 F)(P:state 64 F->Prop)lower phrase leaf:
mapped start ->
(forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached root start q u ->evaluate(q,u)=(r,z) ->YaW r ->lower<=clock z ->P u ->P z) ->
(forall q f xs u b ls rt r z,leaf f=true ->reached root start q u ->YN q f xs ->
QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z) ->
forall fuel q f xs u b ls rt r z,phrase_tree_check phrase leaf fuel f=true ->reached root start q u ->
YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z.
Proof.
intros M Same Atom Terminal;induction fuel as[|n IH];intros q f xs u b ls rt r z Pass At Here Enter call Eval Flow Cut Live;
cbn[phrase_tree_check]in Pass;destruct(leaf f)eqn:Base in Pass;
try solve[exact(Terminal _ _ _ _ _ _ _ _ _ Base At Here Enter Eval Flow Cut Live)].
all:pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
all:destruct(arithmetic_reader 8 f)eqn:Read in Pass;
try solve[destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(YbQ 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live)].
- discriminate Pass.
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YbK root start q u f xs p ls rt At Here Enter)as Root;fold call in Root.
assert(Plan:YdW p call P p).
{ refine(YZr p call P _(phrase_tree_check phrase leaf n)p Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test(Yn _ _ _ _ _ _ Root V)Run Out ltac:(lia)Old). }
pose proof(path_mapped p call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(Ydk no_reads Yg5 a Good s t o(proj1 Ms)Run)D B Old).
- intros a name args Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbK p call a s name args body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(IH _ _ _ _ _ _ _ _ _ Good(Yn _ _ _ _ _ _ Root V)H En Run Out ltac:(lia)
(Same s entry(path_mapped p call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
Definition YeqS:=phrase_tree_check(fun _=>false).
Definition YeqT {F} root(start:state 64 F)P lower leaf M Same:=
YeqR root start P lower(fun _=>false)leaf M Same(fun q u r z Bad=>ltac:(discriminate)).
End Q8Q.

Module Qb3P.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Q85 QP4 QDZ Qvp Q5k QgK Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qg6 Qbd QM8 QiM Qoh Qbb Qcl QeI Q1c QgG Qbc.
Lemma YeqU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec(if blk then block_rows++[YaF]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->
YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->YdH s t(w2n(YE bs))52 ->
Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Lo Roof Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof(Y3Y s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybl s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya7 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);[left|right];lia.
- apply(Yqr t hp stop q Grow);apply(Yep s t hp q R Dom Byte).
intros b len a Seg[L Top];pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Sep.
unfold YU in Sep;apply Keep;lia.
Qed.
Theorem YeqV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfO s tx(YE bs) ->YbW s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->YdH s t(w2n(YE bs))52 ->
YfO t tx(YE bs) /\YbW t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Lo Roof Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YeqU s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Lo Roof Keep)as(Cs&Cr).
destruct(YeqU s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Lo Roof Keep)as(As&Ar).
destruct(YeqU s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Lo Roof Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3P.

Module Qb3Q.
Import Qar.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qg6 Qbd QM8 QiM Qoh Qbb Qcl.
Lemma YeqW {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp q r spec:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec tx_rows ->Yan s tx(record_offset spec)(Yx q) ->
YaP s hp q ->Yan s bs 72(Yx r) ->YaP s hp r ->
Yav(YZ q)r/\w2n bs+80<=w2n(Yx r).
Proof.
intros(h&old&fresh&H&Al&Lim&BsLo&TxLo&BG&TG&Block&Tx&ND&Group&Bounds)Ptr In Sq Rq Sr Rr.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Mem)as(pre&ab&post&Eo&Sb&_).
destruct(Ybl s tx _ fresh spec Tx In)as(pr&aq&ps&Ef&Sa&_).
assert(Ib:List.In ab(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Iq:List.In aq fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In aq(old++fresh))by(apply in_or_app;auto).
pose proof(Y3Y s hp _ _ Group)as Gr.
destruct(proj1 Gr ab Ib)as(Rb&Away).
assert(Eb:r=ab)by(apply(Ya7 s hp hp r ab(proj1 Rr)Rb);pose proof(proj2 Sr);pose proof(proj2 Sb);change(record_offset YaF)with 72 in*;congruence).
assert(Ea:q=aq)by(apply(Ya7 s hp hp q aq(proj1 Rq)(proj1(proj1 Gr aq Ia)));pose proof(proj2 Sq);pose proof(proj2 Sa);congruence).
subst r q;split.
- apply(proj2 Gr ab aq Ib Ia);intro Same.
assert(Cut:old++fresh=pre++ab::(post++fresh))by(rewrite Eo,<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx ab)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(O:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[L|L];change(w2n(n2w 88:word 64))with 88 in*;destruct Rb as(Base&_);unfold sourceBase in Base;lia.
Qed.
End Qb3Q.

Module Qb3R.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QSK Qcp QaA QjI QpK Qacx QuD Qnw Qte.
Theorem YeqX {F}(s t:state 64 F)owner hp item off name key:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner off(Yx item) ->
YaP s hp item ->w2n key+Yau item+7<=w2n(Yx item) ->
Ya s(strlit name)key ->evaluate(YdX off name,s)=(None,t) ->
exists stop out,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx out=Yx item/\Yau out=Yau item/\YaP t stop out.
Proof.
intros M H Al Lim Ts Slot Row Older Key Run.
destruct(Yk9 s t _ name owner(Yx item)key(proj1 M)Ts Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(Yh3 s en hp item Entry Row)as Re.
destruct(YoS en fin hp rv Me He Al Lim Body)as(_&stop&P&A&Span).
assert(Pt:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact P).
destruct(YdCo en fin hp item key _ rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Hp&_&Grown)].
- exists stop,item;split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(Yqr t hp stop item(proj1 Span)(Yh3 fin t hp item Exit Same)).
- unfold Yo in Hp;rewrite P in Hp;injection Hp as<-.
exists stop,(relocated_row item hp ns ord);split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(Yh3 fin t stop _ Exit Grown).
Qed.
End Qb3R.

Module Qb3S.
Import Qar.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qg6 Qbd QM8 QiM Qoh Qbb Qcl Qb3Q Qsm QeI Qacx QpK Q1c.
Theorem YeqY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
YfO s tx(YE bs) ->YbW s bs tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaZ t bs pl rows n bo arr tx log builder/\YfO t tx(YE bs) /\YbW t bs tx.
Proof.
intros M G(hc&c&Hc&Sc&Rc&Wc&Floor) ((ha&a&Ha&Sa&Ra&Wa) &hp&r&H&Sr&R&Width)Low High Addr Run.
pose proof G as(h&old&fresh&Pg&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yo in Pg,Hc,Ha;rewrite H in Pg,Hc,Ha;injection Pg as<-;injection Hc as<-;injection Ha as<-.
destruct(YeqW s bs pl rows n bo arr tx log builder hp a r(Build_record_table 8 20 24 32)G H(or_introl eq_refl)Sa Ra Sr R)as(AwayA&Base).
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(YeqW s bs pl rows n bo arr tx log builder hp c r _ G H Cin Sc Rc Sr R)as(AwayC&_).
destruct(Yd5B s t bs pl rows n bo arr tx log builder addr ret M G Low High Addr Run)as(Gt&Outer).
destruct(YoQ s t bs(Yx r)ret(proj1 M)BG Sr Run)as(en&fin&rv&key&Entry&Exit&Key&T&K&V&Body).
unfold Ya in Key,Addr;rewrite Addr in Key;injection Key as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(Yh3 s en hp r Entry R)as Re.
destruct(YoS en fin hp rv Me He Al Lim Body)as(_&stop&Pf&As&Span).
assert(Pt:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Pf).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj en fin hp r addr(n2w 1)rv(proj1 Re)He Lim Me T K V Body)as Keep.
assert(Peer:forall q,YaP s hp q ->Yav(YZ q)r ->YaP t stop q).
{ intros q Rq Away;apply(Yqr t hp stop q(proj1 Span));apply(Yep s t hp q Rq Dom Byte).
intros b len cell Seg Word;pose proof Rq as((BaseQ&W&Str&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep BaseQ Str b len Seg)as(L&Nn&End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep b len cell L Nn End(proj1(Yfg _ _)Away b len Seg)Word). }
assert(TxSlot:forall off tab,off+8<=72 ->Yan s tx off tab ->Yan t tx off tab).
{ intros off tab Off(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite(Outer tx 72 _(or_intror(conj eq_refl eq_refl)));[exact Cell|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
split;[exact Gt|split].
- exists stop,c;split;[exact Pt|split;[exact(TxSlot 40 _ ltac:(lia)Sc)|exact(conj(Peer c Rc AwayC)(conj Wc Floor))]].
- split;[exists stop,a;exact(conj Pt(conj(TxSlot 8 _ ltac:(lia)Sa)(conj(Peer a Ra AwayA)Wa)))|].
assert(Bslot:Yan t bs 72(Yx r)).
{ destruct Sr as(D&Cell);split;[now rewrite Dom|].
assert(O:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
unfold Yj in*;rewrite(Outer _ _ _ O);[exact Cell|unfold YB;change(w2n(n2w 88:word 64))with 88;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Older:w2n addr+Yau r+7<=w2n(Yx r))by(rewrite Width;lia).
destruct(YdCo en fin hp r addr(Word(n2w 1))rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Pe&_&Grow)].
+exists stop,r;exact(conj Pt(conj Bslot(conj(Yqr t hp stop r(proj1 Span)(Yh3 fin t hp r Exit Same))Width))).
+unfold Yo in Pe;rewrite Pf in Pe;injection Pe as<-;exists stop,(relocated_row r hp ns ord);exact(conj Pt(conj Bslot(conj(Yh3 fin t stop _ Exit Grow)Width))).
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qg6 Qbd QM8 QiM Qoh Qbb Qcl QeI Q1c.
Lemma YeqZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec(if blk then block_rows++[YaF]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->
YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof(Y3Y s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybl s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya7 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(Yqr t hp stop q Grow);apply(Yep s t hp q R Dom Byte).
assert(O:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
intros b len a Seg[L Top];pose proof Ready as(Base&W&Str&Contents).
destruct(YcA s hp _ _ _ _ Contents Base Str b len Seg)as(First&Width&End).
destruct(Apart _ _ _ _ O Seg)as[Hi|Hi];change(w2n(n2w 88:word 64))with 88 in Hi;apply Keep;lia.
Qed.
Theorem Yeqa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfO s tx(YE bs) ->YbW s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YfO t tx(YE bs) /\YbW t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YeqZ s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(YeqZ s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(YeqZ s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3T.

Module Qb3U.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK Qb3T Qr2 QeI.
Theorem Yeqb input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log builder ->YfO en tx(YE bs) ->YbW en bs tx ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YfO last tx(YE bs) /\YbW last bs tx.
Proof.
intros D start Sys Site U P G Cache Indexes Floor Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Yeqa en last bs pl rows n bo arr tx log builder hp next G Hp H(proj1 Span)Cache Indexes Dom Byte Old).
Qed.
End Qb3U.

Module Qb3V.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL Qb3S Qb3U Qr2 QeI QwP.
Definition Yeqc {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
YaZ s bs pl rows n bo arr tx log builder/\YfO s tx(YE bs) /\YbW s bs tx.
Lemma Yeqd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
Yl t=Yl s ->Yeqc s bs pl rows n bo arr tx log builder ->Yeqc t bs pl rows n bo arr tx log builder.
Proof.
intros E(G&Cache&Ix);split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);now rewrite E|exact(conj(Yi3 s t _ _ E Cache)(YdM s t _ _ E Ix))].
Qed.
Theorem Yeqe input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yeqc st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Yeqc last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exact(Yeqd st last bs pl rows n bo arr tx log builder Eq G).
- destruct(Yeqd st en bs pl rows n bo arr tx log builder Entry G)as(MarkG&Cache&Ix).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YeqY en fin bs pl rows n bo arr tx log builder target v Me MarkG Cache Ix Low High Key Mark)as Fin.
destruct(Yeqd fin before bs pl rows n bo arr tx log builder Next Fin)as(Gw&Cw&Iw).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7c input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
pose proof(Yeqb input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Cw Iw Floor Read ltac:(lia))as Both.
exact(Yeqd done_ last bs pl rows n bo arr tx log builder Exit(conj Gt Both)).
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qg6 Qbd QM8 QiM Qoh Qbb Qcl Qb3Q Qsm QeI Qacx QpK Q1c Qb3R Qb3V Q8e.
Theorem Yeqf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->Yeqc s bs pl rows n bo arr tx log builder ->
Ya s(strlit "k")(YE bs) ->evaluate(YdX 40 "k",s)=(None,t) ->
Yeqc t bs pl rows n bo arr tx log builder.
Proof.
intros M(G& (hc&c&Hc&Sc&Rc&Wc&Floor) & (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Key Run.
pose proof G as(hp&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
set(buf:=YE bs)in*.
assert(Fit:w2n buf+64<=dimword 64).
{ pose proof(proj1 Rc)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((Off&Nn&Or) &_&_&_) &_).
change(w2n buf+64<=18446744073709551616);change(w2n hp<=2952790016)in Lim;lia. }
destruct(Yd7l s t bs pl rows n bo arr tx log builder M G Fit Key Run)as(Gt&Outer).
destruct(YeqX s t tx hp c 40 "k" buf M H Al Lim TG Sc Rc ltac:(rewrite Wc;lia)Key Run)as(stop&out&P&Al0&Grow&Same&Size&Ro).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
assert(Record:forall base len off tab,Ydi(Ybq bs pl rows n log bo arr builder tx)tx base len ->off+8<=len ->Yan s base off tab ->Yan t base off tab).
{ intros base len off tab O Off(D&V);split;[now rewrite Dom|unfold Yj in*;rewrite(Outer base len _ O);[exact V|unfold YB;destruct(Bounds _ _ O)as(_&_&Top);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
assert(TxO:Ydi(Ybq bs pl rows n log bo arr builder tx)tx tx 72)by(right;auto).
assert(BO:Ydi(Ybq bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
destruct(Yk9 s t 40 "k" tx(Yx c)buf(proj1 M)TG Sc Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(Ykj en fin hp c buf(n2w 1)rv(proj1(Yh3 s en hp c Entry Rc))He Lim Me T K V Body)as Keep.
pose proof(Y3Y s hp _ _ Group)as Gr.
assert(Member:forall base specs items spec q,(forall x,List.In x items ->List.In x(old++fresh)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->
Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->List.In q(old++fresh)).
{ intros base specs items spec q Side Re In Slot R.
destruct(Ybl s base specs items spec Re In)as(pr&actual&po&E&S0&_).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite E;apply in_elt).
assert(Eq:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)(proj1(proj1 Gr actual I)));pose proof(proj2 Slot);pose proof(proj2 S0);congruence).
now rewrite Eq. }
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(L:forall q,List.In q old ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
assert(Ri:forall q,List.In q fresh ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
pose proof(Member tx tx_rows fresh _ c Ri Tx Cin Sc Rc)as Ic.
assert(Peer:forall q,List.In q(old++fresh) ->YaP s hp q ->Yau q=20 ->YaP t stop q).
{ intros q Iq Rq Width;assert(Ne:Yx c<>Yx q)by(intro Eq;pose proof(Ya7 s hp hp c q(proj1 Rc)(proj1 Rq)Eq)as ->;lia).
apply(Yqr t hp stop q(proj1 Grow));apply(Yep s t hp q Rq Dom Endian);intros base len cell Seg Cont.
pose proof Rq as((B&W&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep B Str base len Seg)as(Low&Bytes&End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep base len cell Low Bytes End(proj1(Yfg _ _)(proj2 Gr c q Ic Iq Ne)base len Seg)Cont). }
split;[exact Gt|split].
- exists stop,out;split;[exact P|rewrite Same;split;[exact(Record tx 72 40 _ TxO ltac:(lia)Sc)|exact(conj Ro(conj(eq_trans Size Wc)Floor))]].
- split.
+exists stop,a;exact(conj P(conj(Record tx 72 8 _ TxO ltac:(lia)Sa)(conj(Peer a(Member tx tx_rows fresh(Build_record_table 8 20 24 32)a Ri Tx(or_introl eq_refl)Sa Ra)Ra Wa)Wa))).
+exists stop,b;exact(conj P(conj(Record bs 80 72 _ BO ltac:(lia)Sb)(conj(Peer b(Member bs _ old _ b L Block Bin Sb Rb)Rb Wb)Wb))).
Qed.
End Qb3W.

Module Qb3X.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaZ s bs pl rows n bo arr tx log builder ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YaZ t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd4p s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qb3P Qb3W Qb3V QeI Qr2 QwP.
Lemma Yeqg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
Yeqc s bs pl rows n bo arr tx log builder ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yeqc t bs pl rows n bo arr tx log builder.
Proof.
intros(G&C&I)Data Dom Byte;pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
exact(conj(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)(conj(Yw8 s t _ _ C Gl Dom Byte Mem)(YEj s t _ _ I Gl Dom Byte Mem))).
Qed.
Theorem Yeqh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=YE bs in mapped s ->Yeqc s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yeqc t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Ready Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exact(Yeqg s t bs pl rows n bo arr tx log builder Ready Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yeqg s en bs pl rows n bo arr tx log builder Ready Before De Be)as Ren.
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
destruct(Yeqd en entry bs pl rows n bo arr tx log builder eq_refl Ren)as(Ge0&Ce&Ie);pose proof Ge0 as(hp&_&_&H&_);
assert(Hz:Yo z hp)by(unfold Yo;rewrite Gz;exact H);
pose proof(YeqV entry z bs pl rows n bo arr tx log builder hp hp Ge0 H Hz(N.le_refl _)Ce Ie(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Lo Floor Around)as Both;
pose proof(Y4r entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(Yeqf u mid bs pl rows n bo arr tx log builder Mu(Yeqd z u bs pl rows n bo arr tx log builder eq_refl(conj Gz0 Both))Key Write)as Gm.
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yeqg mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qb3X.

Module Qb3Y.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 Qb9 Qoh Qnw QSK QzW QeP QVB QjI Qbd Qcl Qbb QdS Qd2 QM8 Qg6 Qfx Qfi QDq Qu0 Qant.
Theorem Yeqi {F}(s t:state 64 F)owner hp tab stop row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
sourceBase<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp<=w2n Yz ->
record_offset row+8<=72 ->YNT row ->YAq s owner tab stop row ->
Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
globals t=globals s/\exists item,Yan t owner(record_offset row)(Yx item) /\
Yx item=tab/\Yau item=record_key_size row/\YaP t hp item.
Proof.
intros M Ts H Base Gap Lim Off Compat Stored Key Run.
destruct(ProofBatch0049.Qu0.YcaL s t owner hp tab stop row name key M Ts H ltac:(unfold sourceBase in Base;lia)Gap Lim Off Stored Key Run)as(G&SlotT&_).
destruct Stored as(Slot&Span&Empty).
destruct(YcnA s tab stop row ltac:(lia)Compat Empty)as(item&Addr&Size&Str&Before).
destruct(Yk9 s t _ name owner tab key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(R:Ybe en stop item).
{ change(YaB(Yl s)stop item)in Before;rewrite<-Entry in Before;destruct Before as(B&W&Wide&C);split;[exact B|split;[exact W|split;[exact Wide|now apply YJg]]]. }
assert(Root:Yd6 en(Yx item)).
{ rewrite Addr;change(Yd6(Yl en)tab);rewrite Entry;destruct Empty as(ks&ns&ord&half&_&_&Root&_);exact Root. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
rewrite<-Addr in T.
destruct(Yd65 en fin stop item _ rv R Root Me T V Body)as(_&Row).
split;[exact G|exists item;split;[now rewrite Addr|split;[exact Addr|split;[exact Size|]]]].
apply(Yqr t stop hp item(proj1 Lim));exact(Yh3 fin t stop item Exit Row).
Qed.
End Qb3Y.

Module Qb3Z.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qfx Qaz QhK Qg6 QM8 Qr2 QeI QjY QdS Qac Qeb QaQ Qb3Y QaYY Qd2 Qbb Qcl QaW Qant.
Theorem Yeqj {F}(start sys mid mark after:state 64 F)target lower bs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->Yr1 sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
exists tx,FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\YfO after tx(YE bs) /\YbW after bs tx.
Proof.
intros M B At U S Time Base Init(h&Ph&Floor)New E Key Mark.
destruct(YtI start sys mid lower M B At U S Time New)as(tx&Ptr&Ts&Gbs&Dmid&_&Older).
change(Yo sys h)in Ph;unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as<-.
pose proof(proj1(proj2 Init))as LowKey.
destruct(YNr start sys mid M B At New)as(owner&hp&_&Step&To&Hp&Al&Lim&Rows).
rewrite Ts in To;injection To as<-.
assert(MarkM:mapped mark)by(change(mapped(Yl mark));rewrite E;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M At))).
assert(Tm:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord tx));rewrite E;exact Ts).
assert(Hm:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
change(records_in_order(Yl mid)tx(Yab tx(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&stop&Start&Stored&Bound&More).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Yeqi mark after tx hp src stop row "addr" target MarkM Tm Hm ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(8+8<=72);lia) (Qcl.tx_row_compatible row In)Stored Key Mark)as(Gl&item&Slot&Addr&Width&R).
assert(Ha:Yo after hp)by(unfold Yo;rewrite Gl;exact Hm).
assert(Ta:FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))by(now rewrite Gl).
destruct(Ycx6 start sys mid mark after target M B At New E Key Mark)as(o&top&src2&end2&_&_&Before&Span&_&T2&H2&_&_&Later).
rewrite Ta in T2;injection T2 as<-;unfold Yo in H2;rewrite Ha in H2;injection H2 as<-.
set(codeRow:=Build_record_table 40 52 56 8).
assert(Member:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow Member ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(One:records_in_order after tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Code|split|apply N.le_refl]).
destruct(Yduw after tx ct ce hp[codeRow]codeRow ltac:(lia)End(Qcl.tx_row_compatible _(or_intror Member)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
assert(Ib:Yr1 mid bs)by(apply(Ycn7 sys mid bs Init Dmid);intros a Lo Fit;apply Older;[unfold sourceBase in Base;lia|lia]).
change(Yr1(Yl mid)bs)in Ib;rewrite<-E in Ib.
destruct(Ycx8 start sys mid mark after target tx M B At New E Key Mark Ts ltac:(unfold sourceBase in Base;lia))as(_&D&_&Keep).
assert(Ia:Yr1 after bs)by(apply(Ycn7 mark after bs Ib D);intros a Lo Fit;apply Keep;[unfold sourceBase in Base;lia|lia]).
exists tx;split;[exact Ta|split].
- exists hp,c;split;[exact Ha|split;[exact Sc|split;[exact Rc|split;[exact Wc|lia]]]].
- split;[exists hp,item;exact(conj Ha(conj Slot(conj R Width)))|apply(Ydux after bs hp);[pose proof(proj1 Init);lia|lia|exact Ha|exact Ia]].
Qed.
End Qb3Z.

Module Qb3a.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qfx Qaz QhK Qg6 QM8 Qr2 QeI QjY QdS Qac Qeb QaQ Qb3Y QaYY Qd2 Qbb Qcl QaW Qant Qdz Qgb Qas Qaq Qb3Z Qb3R Qb1 QLA QaRD Qa5 Qap.
Theorem Yeqk {F}(start sys mid mark after second t:state 64 F)target lower bs pl rows n bo arr tx log builder:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->Yr1 sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->YaZ second bs pl rows n bo arr tx log builder ->
96<=w2n target ->w2n target+24<=w2n bs ->Ya second(strlit "addr")target ->evaluate(YdX 8 "addr",second)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\YfO t tx(YE bs) /\YbW t bs tx.
Proof.
intros M Base At U S Time Low Init Floor New E Key Mark Frame G L Fit Addr Run.
destruct(Yeqj start sys mid mark after target lower bs M Base At U S Time Low Init Floor New E Key Mark)as(o&To&_&Acc&_).
destruct(Ycx6 start sys mid mark after target M Base At New E Key Mark)as(owner&hp&src&edge&Ma&_&Before&Span&Limit&Ts&H&Slot&Live&Later).
pose proof G as(h&_&_&Hg&Al&_&Bg&Tg&_&Tx&_).
change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx))in Tx;rewrite Frame in Tx;change(FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in Ts,To;injection Ts as<-;injection To as<-.
change(Yo(Yl second)h)in Hg;rewrite Frame in Hg;change(Yo after h)in Hg;unfold Yo in Hg;rewrite H in Hg;injection Hg as<-.
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Ma).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx));rewrite Frame;exact Tx).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact H).
destruct(Y2f after second tx Frame Acc)as(h&item&Ptr&Si&Row&Width);unfold Yo in Ptr;rewrite Hs in Ptr;injection Ptr as<-.
assert(Src:Yan second tx 8 src)by(change(Yan(Yl second)tx 8 src);rewrite Frame;exact Slot).
assert(Ai:Yx item=src)by(pose proof(proj2 Si)as X;pose proof(proj2 Src)as Y;congruence).
destruct(YeqX second t tx hp item 8 "addr" target Ms Hs Al Limit Ts2 Si Row ltac:(rewrite Ai,Width;lia)Addr Run)as(stop&out&P&_&Grow&Aout&Wout&R).
destruct(Yd7V second t bs pl rows n bo arr tx log builder target Ms G L ltac:(lia)Addr Run)as(Gt&Keep).
assert(Sout:Yan t tx 8(Yx out)).
{ rewrite Aout;destruct Si as(D&V);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|unfold Yj in*;rewrite(Keep tx 72 _(or_intror(conj eq_refl eq_refl)));[exact V|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
set(codeRow:=Build_record_table 40 52 56 8).
assert(In:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow In ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(Cs:YAq second tx ct ce codeRow)by(change(YAq(Yl second)tx ct ce codeRow);rewrite Frame;exact Code).
assert(Ls:YHe second edge src 20 24)by(change(YHe(Yl second)edge src 20 24);rewrite Frame;exact Live).
pose proof(YcaK second t tx hp src edge ct ce 20 24 codeRow "addr" target Ms Ts2 Hs ltac:(unfold sourceBase in Low;lia)Before Gap ltac:(lia)ltac:(cbv[codeRow record_offset];lia)Src Ls ltac:(unfold Yky;lia)Span Cs Addr Run)as Ct.
assert(One:records_in_order t tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Ct|split|apply N.le_refl]).
destruct(Yduw t tx ct ce stop[codeRow]codeRow ltac:(lia)ltac:(lia) (Qcl.tx_row_compatible _(or_intror In)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
destruct(Ycx9 start sys mid mark after second t target lower tx hp M Base At New E Key Mark Frame Addr Run Ts2 Hs U S Time)as(H0&Old).
destruct Floor as(h&Ph&Bound);unfold Yo in H0;rewrite Ph in H0;injection H0 as ->.
destruct(Old ltac:(unfold sourceBase in Low;lia))as(_&Dom&_&Mem).
assert(It:Yr1 t bs)by(apply(Ycn7 sys t bs Init Dom);intros a Lo BoundA;apply Mem;[unfold sourceBase in Low;lia|lia]).
assert(Co:w2n(YE bs)+59<=w2n(Yx c))by lia.
split;[exact Gt|split;[exists stop,c;exact(conj P(conj Sc(conj Rc(conj Wc Co))))|split]].
- exists stop,out;exact(conj P(conj Sout(conj R(eq_trans Wout Width)))).
- apply(Ydux t bs stop);[pose proof(proj1 Init);lia|lia|exact P|exact It].
Qed.
End Qb3a.

Module Qb3b.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS QaiA Qb3a QeI Qr2.
Theorem Yeql input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->Yr1 sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->
exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\
Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\YaZ st bs pl rows n bo arr tx log builder/\YfO st tx(YE bs) /\YbW st bs tx/\exists result,Yl result=Yl last/\Yd7X sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial Floor;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yd7Y input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)
as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qu0.YcaM start sys mid mark after target M(Yae _ _ _ D)At Fresh Frame Addr Mark)
as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))
as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycvs _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:YaZ second bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd7V second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc1 second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st target=memory sys target)by(exact(Ydb8 start sys mid mark after second st target lower tx h M(Yae _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeqk start sys mid mark after second st target lower bs pl rows n bo arr tx log builder M(Yae _ _ _ D)Fsite U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Base Initial Floor Fresh Frame Addr Mark Entry Gs Low High SecondAddr Second)as(_&Cache&Indexes).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(conj Cache(conj Indexes(ex_intro _ result(conj Final Cont)))))))))))).
Qed.
End Qb3b.

Module Qb3c.
Import Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 QaiB QaiC QES Qca Qb3V Qb3T Qb3b.
Theorem Yeqm input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->
Yr1 sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\
w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Yeqc lookup bs pl rows n bo arr tx log builder/\Yd7W sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor BlockOrder.
destruct(Yeql input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor)
as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&Cache&Ix&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yeqe input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P(conj G(conj Cache Ix))Floor Addr Low ltac:(lia)Read End)as After.
destruct(Yeqd last result bs pl rows n bo arr tx log builder Final After)as(Gr&Cr&Ir).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YXY start lookup next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:YaZ lookup bs pl rows n bo arr tx log builder).
{ apply(Yd4p result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(Ymz input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YdbC lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yl result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(YdbA input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
pose proof(Yeqa result lookup bs pl rows n bo arr tx log builder hp next Gr Ptr Hn(proj1 Span)Cr Ir Dom Byte(fun a _=>Keep a))as Both.
exact(conj(conj Gl Both)Done).
Qed.
End Qb3c.

Module Qb3d.
Import QaA QCb Qbp Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qa8 QaiD QahE QaiE Qdw QiB Qb3X Qb3c Qb3V Qb3T Qr2 QeI QaI Qbz QcA.
Definition Yeqn {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
(Yam s bs pl rows n bo arr tx log builder msg fence first/\ YfO s tx(YE bs) /\YbW s bs tx) /\
(w2n bs<=w2n(Yaa(memory s)msg 152) /\w2n bs<=w2n(Yaa(memory s)msg 160)).
Theorem Yeqo input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFt sys bs pl rows n bo arr ->Yr1 sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yj wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yaj bs tx/\w2n YG<=w2n bs) /\YaZ wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcV wrapper bs pl rows n bo arr tx log builder msg fence first/\Yeqn wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(Yeqm input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ymz input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof(proj1 Group)as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yeqh lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
destruct(Yeqd codefin ready bs pl rows n bo arr tx log builder Frame Fin)as(Gr&Cr&Ir).
destruct(Yd7g YF9 Yla Yhe ready extlast ret returning_system_constructor_path Ext)
as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaO _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczO input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(YdZP _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(YcvH sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdbE start wrapper msg target lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yl ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y49 ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YczT ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
split;[exact Active|split;[split;[exact(YczU wrapper bs pl rows n bo arr tx log builder msg hp first Active)|]|]].
- apply(Yeqa ready wrapper bs pl rows n bo arr tx log builder hp next Gr Ptr Hn ltac:(lia)Cr Ir Dom Byte);intros a _ Fit;exact(Keep a Fit).
- pose proof(proj2 P1)as FirstSlot;pose proof(proj2 P2)as OtherSlot.
unfold Yaa,Yj in*;rewrite FirstSlot,OtherSlot;cbn;lia.
Qed.
End Qb3d.

Module Qb3e.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QgK QcW.

Import Qara Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG Qarx Qjw Qeu Qco QdT QaV QfW Qoe Qary Qarz Qc6 Qgj QeP Qoh QcU QlC Qeq Qc8 Qbb Qav1 Q7P QrA Qab Qav QKQ Qbv QuJ Qfk QmI Qsk Qbi QjP Qaur QmW Qav2 QEg QcK Qi1 QaL Qbp Qb9 QavP QavQ QadK Qap QadM Qa3 QaF Qnw Qbc Qa8 Qgr Qc0 QhR Q63 Qbo Qbn Q74 Qbj QaI QaG Qfu Qb3d Qah QAN Qf8 QazK Qce QbJ.
Import Qxo Qib Qdo QaS Qgh QbK Qae ProtectedGlobal Qbw.
Definition Yeqp:=Yqa YL4(strlit "acct_new").
Lemma Yeqq:arena_check Yeqp(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Y0S {F} low:@Y6T(YaJ low)F(Yh guestFn_acct_empty).
Proof.
refine(YpB _(YsE low)_ _ _ Yeqq).
exact(@YCx(YaJ low)(YsE low)F YL4(strlit "acct_new")(YbJC low)).
Qed.
Lemma Y0R {F}:@Y6T YEA F(Yh guestFn_acct_empty).
Proof.
refine(YpB _ Y8B _ _ _ Yeqq).
exact(@YCx YEA Y8B F YL4(strlit "acct_new")Ybk8).
Qed.
End Qb3e.

Module Qb3f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.

Import Q8Q.
Theorem Yeqr {F}(x z:state 64 F)f args b ls rt r(P:state 64 F->Prop)lower phrase leaf n:
let call:=set_locals ls(dec_clock x)in
mapped call ->
(forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached b call q u ->evaluate(q,u)=(r,z) ->YaW r ->lower<=clock z ->P u ->P z) ->
(forall q g xs u child ll sh o t,leaf g=true ->reached b call q u ->YN q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t) ->
leaf f=false ->phrase_tree_check phrase leaf(S n)f=true ->
QJ.entry_call x f args b ls rt ->evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z.
Proof.
intros call Mu Same Atom Terminal Base Pass(vs&Args&Look&Tick)Eval Flow Cut Live.
rewrite(proj1 Mu:code x=Yi)in Look.
cbn[phrase_tree_check]in Pass;rewrite Base in Pass.
destruct(arithmetic_reader 8 f)eqn:Read in Pass.
{ destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(YbQ 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live). }
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Eq _ _;subst p|discriminate Look].
assert(Plan:YdW b call P b).
{ refine(YZr b call P _(phrase_tree_check phrase leaf n)b Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped b call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(Ydk no_reads Yg5 a Good s t o(proj1 Ms)Run)D B Old).
- intros a name argv Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbK b call a s name argv body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeqR b call P lower phrase leaf Mu Same Atom Terminal n _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped b call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
End Qb3f.

Module QS7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrq Q8Q Qbg Qag Qac QNR Qao QaV Qbh QcR Qa3 Qah ProtectedGlobal Qb3e Qxo QaM QdW Qb0F Qam.
Import Qcw Qbq Qgj QxU.
Definition YSA(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
|_=>false end.

Lemma Y0r q:YSA q=true ->q=after_block_read.
Proof.
unfold YSA;repeat match goal with
| |- context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro H;repeat rewrite Bool.andb_true_iff in H;decompose[and]H;
repeat match goal with H0:bool_decide(_=_)=true|- _=>apply bool_decide_spec in H0;subst end;reflexivity.
Qed.
Definition account_leaf f:=existsb(fun k=>bool_decide(f=k))(map strlit
["sk_make";"acct_empty"]).
Definition Ys9 q:=YSA q||Yepe q.
Definition Yeqs q g:=account_leaf g=true \/(g=strlit "htab_set" /\exists tab,q=Yku tab).
Example account_calls_checked:forallb(phrase_tree_check Ys9 account_leaf 6)
(map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yeqt f:YxH f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
phrase_tree_check Ys9 account_leaf 6 f=true.
Proof.
intros Pass NC NB;pose proof account_calls_checked as Pos;rewrite List.forallb_forall in Pos;apply Pos.
unfold YxH in Pass;apply existsb_exists in Pass as(g&In&E);apply bool_decide_spec in E;subst g.
cbn[map List.In]in In|-*;repeat destruct In as[<-|In];intuition congruence.
Qed.
Example empty_account_keys:forallb(fun key=>call_global_check key(preserves_key key 5)(Yh guestFn_acct_empty))dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yequ {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->QJ.entry_call x(strlit "acct_empty")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
scan z/\forall a,Yir pl bo a ->memory z a=memory call a.
Proof.
intros M Enter call Eval Flow scan(Gr&Ix)Region Pl Bo.
destruct(YcF x z(strlit "acct_empty")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&Fit&End&_).
destruct(Y0S(w2n h)call z _ M(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Eval I)as(top&Top&Grow).
destruct(Y0R call z _ M(ex_intro _ h(conj Ptr Al))Eval I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YVX call z h v M Ptr Max Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
- refine(Yeoy call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h top 48 ltac:(lia)ltac:(lia)ltac:(lia)
M Gr Ix Region Ptr Top Align Grow _ D B(fun a Bound _=>Keep a ltac:(lia))).
intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbG k _(Ybx k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 M)Eval).
- intros a[L|[_ Bound]];apply Keep;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.

Import Qb3f.
Theorem Yeqv {F}(x z:state 64 F)lower site f args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->YxH f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->scan u ->scan t/\forall a,Yir pl bo a ->memory t a=memory u a) ->
(forall q g xs u p loc sh o t,Yeqs q g ->g<>strlit "acct_empty" ->
reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->scan sub ->
scan t/\forall a,Yir pl bo a ->memory t a=memory sub a) ->
scan z/\forall a,Yir pl bo a ->memory z a=memory call a.
Proof.
intros M W NC NB Here Enter call Eval Flow Cut scan Init Region Pl Bo Witness Calls.
set(P:=fun s=>scan s/\forall a,Yir pl bo a ->memory s a=memory call a).
assert(Non:account_leaf f=false).
{ unfold YxH in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yeqr x z f args body ls rt r P lower Ys9 account_leaf 5 M _ _ _ Non
(Yeqt f W NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros u t Mu E D B(Gr&Words).
split;[exact(Yx6 u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)D B Region Gr)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(Words a A).
- intros a u o t A At Run Out Time(Gr&Words);apply orb_true_iff in A as[A|A].
+apply Y0r in A;subst a.
destruct(Witness u o t At Run Out Time Gr)as(Next&Keep).
split;[exact Next|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
+destruct(Y9h a A)as[tab ->].
destruct(YQe tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
assert(Gsub:scan(set_locals ll(dec_clock u))).
{ exact(Yx6 u(set_locals ll(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu eq_refl eq_refl eq_refl eq_refl Region Gr). }
destruct(Calls(Yku tab)(strlit "htab_set")(Ym2 tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time Gsub)as(Next&Keep).
split;[|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
exact(Yx6 fin(set_locals(locals u)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl eq_refl Region Next).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time(Gr&Words).
assert(Next:scan t/\forall a,Yir pl bo a ->memory t a=memory sub a).
{ destruct(decide(g=strlit "acct_empty"))as[->|Other].
- exact(Yequ u t xs p loc sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _(M:mapped call)At)En Run Out Gr Region Pl Bo).
- exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Gr). }
split;[exact(proj1 Next)|intros a A;exact(eq_trans(proj2 Next a A)(Words a A))].
Qed.
End QS7.

Module Q1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3O Qcw Q8Q QNR QdP Qbw Qbg QcD Qag Qac Qaa QJ Qao QaV Qbq QaU QgI QQ QG Qaf Qab Qbp Qad QcJ QaR QbR QU QN QT Qaw Qae QS7 Qb3e Qxo QGY QdW Qam Qa3 Qah ProtectedGlobal Qwe QcR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition Y6V f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "ws_storage_root_of") ||bool_decide(f=strlit "acct_empty").
Example deployable_body_checked:YeR Ylh(phrase_tree_check YSA Y6V 7)deploy=true.
Proof. vm_compute;reflexivity. Qed.

Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).

Definition Yeqw(root:prog 64):=forall site f args x body ls rt r z,
f=strlit "htab_set" ->
reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->registered call ->registered z/\forall a,watch a ->memory z a=memory call a.

Definition Yeqx(root:prog 64):=Yeqw root/\
(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->registered z/\forall a,watch a ->memory z a=memory x a).



Definition Yeqy:=Yeqw deploy.
Definition Yeqz:=Yeqx deploy.
Theorem Yer0(root:prog 64)
(Checked:YeR Ylh(phrase_tree_check YSA Y6V 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry(Yh guestFn_acct_empty)s/\
exists v,evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->Yeqx root ->registered entry ->Q entry ->
Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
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
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|
intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y6V f=true ->reached root entry site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe&Reg&W).
unfold Y6V in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter||apply bool_decide_spec in Storage.
+destruct(Updates site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg)as(R&K).
split;[exact(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbK root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbK root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Y0S(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top&Top&Grow).
destruct(Y0R call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YVX call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbG k _(Ybx k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(YgG call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite<-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YSA q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->
YaW r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe&Reg&W);apply Y0r in Match;subst q.
destruct(Y2b x z r(YP _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:YdW root entry P root).
{ apply(YZr root entry P Ylh(phrase_tree_check YSA Y6V 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(Ydk no_reads Yg5 p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbK root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YeqR root entry P lower YSA Y6V M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
Theorem Yer1(root:prog 64)
(Checked:YeR Ylh(phrase_tree_check YSA Y6V 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->Yeqx root ->registered entry ->Q entry ->
Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros Frame;apply(Yer0 root Checked Q t rv).
intros s z h top Reg Heap _;exact(Frame s z h top Reg Heap).
Qed.




End Registration.
End Q1e.

Module Q9I.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw7 QfZ Qas Qa5 Qaq Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Import Q2c QVD QaI Qaw8 Qb2 QAy.
Theorem Yer2 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall x,Ycy key(Yau dst)x ->exists b n,YmT owns rows b n/\YB b n x) ->
w2n key+Yau dst<=dimword 64 ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaB s hp dst ->YcY s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yt2 segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yv2 segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Yo4 hp segments records zones more records zones/\
YaB t top(YdA dst arrays) /\YcY t top owns(YdA dst arrays::rows) /\
(forall r,List.In r(YdA dst arrays::rows) ->Yt2 more records zones r) /\
(forall b len a,Yeo s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,YmT owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yeo s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcY s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YBW s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ync s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,Ycy key(Yau dst)x ->exists b n,YmT protected rows b n/\YB b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YeI4 s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yv2 segments hp top).
assert(Shape:more=segments \/(more=Ypf segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yv2;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ypj s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YYD s t hp top directory segments records zones dst(YdA dst arrays)Dir
(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Q9I.

Module Qb3g.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QRc Qd5 QlS Qty.
Theorem Yer3 {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:
YcM s hp dir parts records zones ->Yo4 hp parts records zones more rs zs ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YAC s hp parts records zones msg ->
(forall a,YB msg 176 a ->memory t a=memory s a) ->
(forall warm,List.Forall2(YaR s msg)message_access_rows warm ->(forall r,List.In r warm ->Ybe s hp r) ->forall r,List.In r warm ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
YAC t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Fields Keep.
assert(Below:forall b len,Ycw parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycw parts records zones b len ->Ycw more rs zs b len).
{ intros b len R;exact(YW6 hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom Fields)|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(Keep warm Bind(fun q J=>proj1(Items q J))r I)).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qb3g.

Module QVL.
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
Import Qb2 QZa QeH Qb3g Qty Qb3H QiC.
Theorem Yer4(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->Yeoe s spec dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycy key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp/\Yx row=dst/\YaB t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yys s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YZQ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yeb2;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yeof s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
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
assert(Query:forall x,Ycy key(Yau item)x ->exists b len,YmT extended peers b len/\YB b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yau item<=dimword 64)by congruence.
destruct(Yer2 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yx item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YTY t tx _ pre item post arrays);rewrite<-FreshEq.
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
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycw parts records zones packet(w2n stop-w2n packet) ->
Ycw more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yer3 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.

Theorem Yer5(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->Yeoe s spec dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycy key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Init In Supported Slot Fit Query T K V Run.
exact(proj2(Yer4 track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M Init In Supported Slot Fit Query T K V Run)).
Qed.

Theorem Yer6(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycy key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof. intros regular base Cover Map Init In Offset;apply(Yer5 track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover Map Init In(or_introl Offset)). Qed.

Theorem Yer7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycy key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof. apply(Yer6 true). Qed.


Theorem Yer8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycy key(record_key_size spec)x ->exists b len,regular b len/\YB b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V Run.
refine(proj1(Yer7 s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin Supported Slot Fit _ D K V Run)).
intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
Qed.
End QVL.

Module Qb3h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb2z QeH QYf Q1x QaR QQ QG Qaa Qac Qab QN QT Qaf QJ QnS QbV Qaz QxE QEt Qeu QdT QAx Qjw Qak Qa8 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaH Qaan Qar QaA QaI Qbj Qarz Qc6 Qgj Qb32 Qoh Qaq Qas QaW Qbb QbA Qb9 Qad QY Qa5 QZ QaQ QU QbG QlP Qbt QbQ QaO.
Import lemmas.
Import Qn6 Qbj Qoh QfZ Qbd QwK QAz Qbs.
Theorem Yer9 {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
Y7 s bs tx msg fence first owns ->List.In spec(block_rows++[YaF]) ->
Yj s bs(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybe s h r) ->
forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybl s bs _ _ spec Block Member)as(pre&target&post&Old& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(pre++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(pre++target::tail)).
{ intros q I;exact(proj2(middle_members pre tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yhp s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(pre++target::tail))by apply in_elt.
assert(Ne:Yx target<>Yx r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yx pre)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base&Width&Wide&Contents).
destruct(YcA s hp _ _ _ _ Contents Base Wide b len Seg)as(L&Size&Hi).
exact(Ykj s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi
(proj1(Yfg _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End Qb3h.

Module Qb3i.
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
Import QeH Qb3g Qty Qb3h Qb3H QiC.
Theorem YerA(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->
YeoZ s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yys s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YZQ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yeb2;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yeob s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime&Protected).
pose proof(Yer9 s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybe s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(Yeoa s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yer2 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YTY t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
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
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycw parts records zones packet(w2n stop-w2n packet) ->
Ycw more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yer3 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.

Theorem YerB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->
YeoZ s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof. apply(YerA true). Qed.


Theorem YerC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhY s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Bin Tin Sz D S Row T K V Run.
refine(proj1(YerB s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns(fun _ _ H=>H)M Init Bin D _ T K V Run)).
right;exists tr,src;auto.
Qed.
End Qb3i.

Module Qb3j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q1e QcJ QaR QVL Qb3i QRS QdA QaA QbG Qar Qab QQ Qgj Qc6 Qvn Qbb QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaH Qag QdW Qam Qwe QcR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qb3F QxU Qih Qck Qax QwF.
Definition YerD q:=match q with
|Call _ f _|DecCall _ _ f _ _=>YIz f&&negb(read_mark q)
|_=>false end.
Example deploy_reads_only:forallb(YaG YerD Ycwc)(functions guestAst)=true/\
excludes_site YerD Ycwc deploy=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YUs(p:prog 64):=p=deploy \/p=Yh guestFn_get_account \/p=Yh guestFn_get_pre_state_account.
Lemma Y2E {F}(root:prog 64)(en u:state 64 F)key actual:YUs root ->
code en=Yi ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf8 YFF(fun _=>false)YIz Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)
as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(Yepr root en key C ltac:(destruct Source as[->|[->| ->]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold Yepd in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_&Args);apply YcNX in Args;
cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[Ym2 ?f]=>destruct(Yz6 x f _ _ _(YP _ _ C _ _ Visit)Enter)
as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;
cbn[YTW]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.

Theorem YerE {F}(root:prog 64)(s u:state 64 F):YUs root ->
code s=Yi ->reached root s setter u ->
exists field holder tab key,(field=Qgj.Ysi \/field=block_reads) /\
YDA u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf8 YFF(fun _=>false)YIz Decl Parents root s u setter
C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:YcwZ args=true).
{ destruct site;cbn[YN]in Here;try contradiction;
destruct Here as[-> ->];change(negb(YcwZ args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold YcwZ in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:Y9P ?f ?xs=true|- _=>
rewrite(YcNX f xs H)in Enter;
destruct(Yz6 caller f setter ls rt(YP _ _ C _ _ Visit)Enter)
as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Definition YerF {F}(en:state 64 F)bs tx msg fence first owns:=
exists key(extra:word 64->N->Prop),Ya en(strlit "addr")key/\
Y7 en bs tx msg fence first(fun b len=>owns b len \/extra b len) /\
Yb5 20(fun b len=>owns b len \/extra b len)key.

Theorem Y6R {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
YUs root ->mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
Yeqw en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched(arg&Addr&Operand)site f args x body ls rt r z ->At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbK root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerE root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Effects:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->YB b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[YDA YTW]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y2E root en call arg key Source(proj1 M)Addr Inside Key)as ->;destruct Operand as(Fit&Words).
exact(Yer6 false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
(Build_record_table 8 20 24 32)dst arg(n2w 1)v owns Sub Mx Reg ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y2E root en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(YerA false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
YaF dst arg(n2w 1)v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity)Slot
(or_introl Operand)Dst Key Val Ev). }
destruct Effects as(Final&Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b&len&O&C);exact(Keep b len a O C).
Qed.
Theorem YerG {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
Yeqy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(Y6R deploy);left;reflexivity. Qed.
End Qb3j.

Module Qb3k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb2z QeH QYf Q1x QaR QQ QG Qaa Qac Qab QN QT Qaf QJ QnS QbV Qaz QxE QEt Qeu QdT QAx Qjw Qak Qa8 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaH Qaan Qar QaA QaI Qbj Qarz Qc6 Qgj Qb32 Qoh Qaq Qas QaW Qbb QbA Qb9 Qad QY Qa5 QZ QaQ QU QbG QlP Qbt QbQ QaO.
Import lemmas.
Import Qn6 Qbj Qoh QfZ Qbd QwK QAz Qbs.

Import QRS QsI QcN QaxV.
Import pan_commonProps.
Import Qb33 QTd Qcj Qmt.
Theorem YerH {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:bool)row dst key value ret:
Y7 s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
(if in_block then True else row<>Yvy) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YO5 s tx bound ->Yj t tx 16=Yj s tx 16 ->
YO5 t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YUo s t tx bound Seed D B Field);intros item Cell Ready.
exact(Yeoj s t bs tx msg fence first owns in_block row dst key value ret
Yvy 1%nat item bound R Member eq_refl Diff Slot Cell
(YaQ s bound item Ready)M T K V Run).
Qed.

Theorem YerI {F}(s t:state 64 F)bs tx msg fence first owns bound:
Y7 s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->YO5 s tx bound ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
YO5 t tx bound.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxEnd Seed D B Keep.
apply(YUo s t tx bound Seed D B).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Yvy tx_rows)by(unfold Yvy,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya7 s h bound q r Rq(YaQ s bound r Ready)).
change(Yj s tx 16=Word(Yx q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Yda s bound r b len Ready Seg)as(L&H).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.

Lemma YN2 {F}(s:state 64 F)bs tx msg fence first owns bound hp:
Y7 s bs tx msg fence first owns ->Yo s hp ->
YO5 s tx bound ->YO5 s tx hp.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_)Ptr(r&Slot&Ready).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(In:List.In Yvy tx_rows)by(unfold Yvy,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx _ fs _ Tx In)as(pre&q&post&Eq& (_&Field) &_).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(Yj s tx 16=Word(Yx q))in Field.
pose proof(Ya7 s h bound q r Rq(YaQ s bound r Ready)ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L&W&S&Min&K&N&O&End&C).
destruct Rq as(_&_&_&_&_&_&_&Top&_).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End Qb3k.

Module Qb3l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb2z QeH QYf Q1x QaR QQ QG Qaa Qac Qab QN QT Qaf QJ QnS QbV Qaz QxE QEt Qeu QdT QAx Qjw Qak Qa8 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaH Qaan Qar QaA QaI Qbj Qarz Qc6 Qgj Qb32 Qoh Qaq Qas QaW Qbb QbA Qb9 Qad QY Qa5 QZ QaQ QU QbG QlP Qbt QbQ QaO.
Import lemmas.
Import Qn6 Qbj Qoh QfZ Qbd QwK QAz Qbs.

Import QRS QsI QcN QaxV.
Import pan_commonProps.
Import Qb33 QTd.
Theorem YerJ {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool)row dst key value ret:
Y7 s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
(if in_block then True else record_offset row<>32) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
storage_before s tx fence ->Yj t tx 32=Yj s tx 32 ->
storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab&TxName& (Dom&Field) &Root&Below&End)Preserve.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybl s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(Yeoj s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yx q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yx q);split;[rewrite(YBU s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold Yd6,Yj in*.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.

Import Q1e QcJ QaR QVL Qb3i QRS QdA QaA QbG Qar Qab QQ Qgj Qc6 Qvn Qbb QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaH Qag QdW Qam Qwe QcR.
Import panLang.
Import Qb3j QaU.

Import Qb3k.
Theorem YerK {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:
YUs root ->mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence/\YO5 call tx bound) ->storage_before z tx fence/\YO5 z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg(Storage&Account).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&_&Bl&TxFit&_).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len/\YB b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
destruct(Y6R root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
_ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_&Keep).
assert(Preserve:Yj z tx 32=Yj call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:Yj z tx 16=Yj call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbK _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerE root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDA YTW]in Fields;destruct Fields as(G&_&Slot&Dst&K&Val).
- rewrite Ts in G;injection G as<-;split;[exact(YerJ call z bs tx msg fence first owns false
(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YerH call z bs tx msg fence first owns bound false
(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as<-;split;[exact(YerJ call z bs tx msg fence first owns true
YaF dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YerH call z bs tx msg fence first owns bound true
YaF dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Account Acct).
Qed.

Theorem YerL {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
YUs root ->mapped en ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence/\YO5 call tx fence) ->storage_before z tx fence/\YO5 z tx fence.
Proof. exact(YerK root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qb3l.

Module Qb3m.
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
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qae Qb2y.
Theorem YerM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:
mapped s ->Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
Yl8 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IndexGap)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YJ)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcA s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YJ b len Own Seg);unfold YU in Far;apply Write;lia. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yda s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YeoV s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkD s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(conj Packet IndexGap).
Qed.

Theorem YerN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:
mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->owns log YJ ->
(forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Gr&Cat)Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(YU4 s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);
apply Names;cbn;tauto.
- pose proof Gr as(h&os&fs&ws0&Ph&_&_&_&Tf&MF&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as<-.
refine(YerM s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop(proj1 Span)
ltac:(lia)Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.

Import QCR QTd QsI QZ.
Theorem YerO {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:
Y7 s bs tx msg fence first owns ->Yo s hp ->
owns log YJ ->w2n log+YJ<=w2n tx ->
w2n cap<=w2n hp ->storage_before s tx fence ->YO5 s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
storage_before t tx fence/\YO5 t tx cap.
Proof.
intros(h&os&fs&ws&H&_&_&Bt&Tf&MF&Ff&Fh&_&_&_&Tx&_&Group&_)Ptr
Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as<-;split.
- apply(YC3 s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(YUo s t tx cap Account Dom Byte).
+unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
+intros item Field Ready b len a Seg[Lo Hi].
assert(Member:List.In Yvy tx_rows)by(unfold Yvy,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(Same:q=item).
{ apply(Ya7 s h cap q item Rq(YaQ s cap item Ready)).
change(Yj s tx 16=Word(Yx q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(Yda s cap item b len Ready Seg);apply Write;unfold YU in Far;lia.
Qed.
End Qb3m.

Module QFr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qc6 QY QT QU Qax Qak Qck Qdv QbD Qac Qaf Qao QJ QN Qam.

Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.
Local Definition YerP(e:exp 64):bool:=
match e with
|panLang.Load One addr=>
match addr with
|Op asm.Add args=>
match args with
| [a;b]=>match a with
|Var Global g=>match b with
|Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)
|_=>false end
|_=>false end
|_=>false end
|_=>false end
|_=>false end.
Local Definition YerQ key(e:exp 64):bool:=
match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition YerR(xs:list(exp 64)):bool:=
match xs with[field;key;value]=>
YerP field&&YerQ(strlit "addr")key&&YerQ(strlit "a")value
|_=>false end.
Local Definition YerS:=[Yba(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition YerT(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "jset")&&negb(YerR xs)
|_=>false end.
Local Definition YerU:=Eval vm_compute in call_closure 5000[](Qdv.callees commit).
Local Definition YerV f:=existsb(fun k=>bool_decide(k=f))YerU.
Local Definition is_jset f:=bool_decide(f=strlit "jset").

Local Example commit_jset_checked:
forallb(YqF journal_set_entry is_jset)(functions guestAst)=true/\
forallb(YaG(YhU journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU journal_set_entry(fun _=>false))(fun _=>true)commit=true/\
journal_set_entry commit=false/\journal_set_entry jset=true/\
forallb(YaG YerT YerV)(functions guestAst)=true/\
excludes_site YerT YerV commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_set_decl:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma YerW e:YerP e=true ->e=Yba(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[YerP]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.

Local Lemma YerX key e:YerQ key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.

Local Lemma YerY xs:YerR xs=true ->xs=YerS.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[YerR];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(YerW a Field),(YerX _ _ Key),(YerX _ _ Value).
reflexivity.
Qed.

Theorem YyE {F}(en s:state 64 F)tx:
code en=Yi ->reached commit en jset s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key value,memaddrs s(tx+n2w 16)%w/\Yj s tx 16=Word tab/\
Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Yf8 journal_set_entry(fun _=>false)is_jset Decl Parents
commit en s jset Code Root Off Visit Mark)
as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaT YerT YerV Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=YerS).
{ apply YerY;destruct site;cbn[YN]in Called;try contradiction;
destruct Called as[-> ->];cbn[YerT]in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Yba(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Yba(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcNb caller(strlit "ts")16 ptr E)as(holder&tab&T&Access&Cell& ->).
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
destruct(Ye9 key(eq_sym B))as(k& ->).
destruct(Ye9 value(eq_sym C))as(v& ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End QFr.

Module QEP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QT QU Qax Qbx QaP Qdv Qaf QJ QN.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation destroy:= (Yh guestFn_destroy_account).
Local Abbreviation account:= (Yh guestFn_set_account).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.

Local Definition outside_names:=Eval vm_compute in call_closure 5000[]
(List.map strlit["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition YerZ(e:exp 64):bool:=
match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=
match args with
| [a] =>bool_decide(f=strlit "destroy_account")&&YerZ a
| [a;_] =>bool_decide(f=strlit "set_account")&&YerZ a
| [_;a;_] =>bool_decide(f=strlit "jset")&&YerZ a
|_=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=
negb(journal_set_entry p)&&
match p with
|Seq a b=>framed addr a&&follows_addr a&&follows_addr b
|If _ a b=>follows_addr a&&follows_addr b
|Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b
|DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b
|Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args
|Call(Some(_,Some _))_ _|While _ _=>false
|_=>true
end.
Local Definition Yera:=
match jset with
|DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b
|_=>false
end.
Local Example commit_key_checked:
forallb(YaG journal_set_entry outside)(functions guestAst)=true/\
follows_addr commit=true/\follows_addr destroy=true/\follows_addr account=true/\
journal_set_entry jset=true/\Yera=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_key_declarations:
FLOOKUP Yi(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\
FLOOKUP Yi(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\
FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque functions Yi evaluate.
Local Strategy opaque[outside].

Local Lemma Yerb e:YerZ e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[YerZ].
intro E;apply bool_decide_spec in E;now subst.
Qed.

Local Lemma Yerc {F}(s:state 64 F)f args body ls rt w:
code s=Yi ->forwarded f args=true ->
Ya s addr w ->entry_call s f args body ls rt ->
(body=jset/\Ya(set_locals ls(dec_clock s))key w) \/
(follows_addr body=true/\Ya(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr(vs&Args&Lookup&Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;
apply Yerb in Arg;subst;
unfold Ya in Ptr;
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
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

Local Definition Yerd {F} p(s:state 64 F)w:=
(p=jset/\Ya s key w) \/
(follows_addr p=true/\Ya s addr w) \/excludes_site journal_set_entry outside p=true.

Local Lemma Yere {F} p(s:state 64 F)q u w:
code s=Yi ->follows_addr p=true ->Ya s addr w ->
child_run p s q u ->Yerd q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;
apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold Yerd.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y1X _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame&_) &Next).
right;left;split;[exact Next|].
unfold Ya;rewrite(Ybk _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst[[tag[n h]]|]]|];try discriminate Check;
apply orb_true_iff in Check as[Outside|Forward].
all:try solve[right;right;eapply Yeq;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(Yerc _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside&_) &_).
right;right;eapply Yeq;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_&Keep) &Next).
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y1X _ _ _ _ Keep);exact Ptr.
Qed.

Theorem Yx1 {F}(en s:state 64 F)w:
code en=Yi ->Ya en addr w ->reached commit en jset s ->Ya s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->Yerd p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(YP _ _ Code _ _ Reach)as C.
destruct IH as[(-> &_)|[(Follow&Same)|Excluded]].
+right;right.
assert(Desc:Yera=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[Yera Yh guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside&Suffix);inversion Step;subst;[|exact Suffix].
eapply Yeq;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+exact(Yere p u q v w C Follow Same Step).
+right;right;exact(YC7 _ _(proj1 commit_key_checked)_ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_&Key)|[(Bad&_)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End QEP.

Module QYg.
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
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence/\exists hp,Yo s hp/\YO5 s tx hp.

Theorem Yerf {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
commit_rows t tx fence/\reg t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap(Storage&hp&H&Account)Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
destruct(YyE entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yx1 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YYa commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerN s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(YerO s en bs tx msg fence first owns h log h(proj1 R)H Jown After
(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty&Ready).
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:Yeoe en Yvy tab).
{ apply(Yeoi en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as<-;lia. }
assert(Member:List.In Yvy tx_rows)by(unfold Yvy,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(Yer4 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop Yvy tab key val v owns
Base Me Ren Member Strong Field(proj1 Q)(proj2 Q)T K V Exec)as((hi&row&Hp&Address&New) &Rfin&Cells).
assert(Slots:forall i,i<=64 ->Yj fin tx i=Yj en tx i).
{ intros i Bound;unfold Yj;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(YerJ en fin bs tx msg fence first owns false Yvy tab key val v(proj1 Ren)Member
ltac:(discriminate)Field Me T K V Exec Empty(Slots 32 ltac:(lia))). }
split.
- change(commit_rows(Yl t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(Yj fin tx 16=Word(Yx row));rewrite Slots by lia;congruence.
- split;[exact(Yf9 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QYg.

Module QB9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qdv QJ QN.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation move:= (Yh guestFn_move_ether).

Definition transfer_table_bindings:=List.map strlit["bs";"ts";"sk_buf";"journal";"journal_cap"].

Local Definition Yerg p:=call_closure 5000[](Qdv.callees p).
Local Definition Yerh:=Eval vm_compute in Yerg commit.
Local Definition clear_names:=Eval vm_compute in Yerg clear_storage.
Local Definition move_names:=Eval vm_compute in Yerg move.

Local Definition Yeri p allowed key:=
forallb(Qah.entry_ok key allowed)(functions guestAst) &&
keeps_key key allowed p.
Local Definition Yerj p(names:list funname):=
forallb(Yeri p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.

Local Example transfer_bindings_checked:
Yerj commit Yerh=true/\
Yerj clear_storage clear_names=true/\
Yerj move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi Yerh clear_names move_names.
Local Opaque functions keeps_key Qah.entry_ok forallb.

Local Lemma Yerk {F}(en s:state 64 F)root site names key:
Yerj root names=true ->code en=Yi ->reached root en site s ->
List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold Yerj in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(Yak _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.

Theorem Ym3 {F}(en s:state 64 F)root site:
(root=commit \/root=clear_storage \/root=move) ->
code en=Yi ->reached root en site s ->
forall key,List.In key transfer_table_bindings ->
FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C&D&M).
destruct Scope as[->|[->| ->]].
- exact(Yerk en s commit site Yerh key C Code Visit Key).
- exact(Yerk en s clear_storage site clear_names key D Code Visit Key).
- exact(Yerk en s move site move_names key M Code Visit Key).
Qed.
End QB9.

Module Qb3n.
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

Import Qb31 QiI QaR QiC QbG.

Import Qaur QmW Qaan Qaus Qaq QcW QaA Qtc Qar QFF ProtectedGlobal Qah Qa3 Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qn6 QaR Qyk Qauu Q77 Qzr QbF.

Example collision_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)YsT)Yq3=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yerl {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:
owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->
Ybh s ->w2n msg+176<=w2n packet ->
Y7 s bs tx msg fence first owns ->
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->
evaluate(YsT,s)=(Some(panSem.Return rv),t) ->
Y7 t bs tx msg fence first owns/\
Yl8 t bs pl rows n bo arr tx log buf ws dir floor packet bytes/\
forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yq3 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbG k _(Ybx k 5)YsT(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YVI ->scalar_field[]e).
{ intros d e I;cbn[YVI List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRg YVI s t packet rv Out Empty Fields Run)as(_&Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YVI List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yq in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YeFZ s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+refine(YeoS s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+intros a Small;apply Keep;[lia|now left].
Qed.
End Qb3n.

Module Qb3o.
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


Import QbJ QD9 Qzr QbF QaD Qaw Qky QaF2 QsP QcD Qo9.

Local Opaque YCq create_branch YsT YdI YkP guestAst.
Lemma Yerm {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->
evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.

Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,Yl v=Yl u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:Ya s(strlit "out")packet.

Theorem Yern(Q:state 64 F->Prop)t r:
(forall u v,Yl v=Yl u ->Q u ->Q v) ->
evaluate(create_branch,s)=(r,t) ->finishes r ->P s ->
(forall ls rt mid val,let en:=set_locals ls(dec_clock s)in
QJ.entry_call s(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt ->
reached create_branch s(Yh guestFn_account_deployable)en ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->P en ->P mid/\Q mid/\Ybh mid) ->
(forall en mid val,reached create_branch s(Yh guestFn_process_create_message)en ->
evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->(forall ptr,Ya s(strlit "msg")ptr ->Ya en(strlit "msg")ptr) ->Q en ->P en ->P mid) ->
(forall en mid val,reached create_branch s YsT en ->Ya en(strlit "out")packet ->
Ybh en ->evaluate(YsT,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->
P t/\(r=None ->Ya t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If YCq YsT Skip)creation_call)in*.
assert(Split:exists vs pc ls rt val mid last,
extra.OPT_MMAP(eval s)YD5=Some vs/\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\
evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=YcQ s last(strlit "dep")).
{ destruct Good as[->|(v& ->)];[exact(Yhk _ _ _ _ _ _ _ Run)|exact(Ya8 _ _ _ _ _ _ _ _ Run)]. }
destruct Split as(vs&pc&ls&rt&val&mid&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;set(after:=set_var(strlit "dep")val(set_locals(locals s)mid))in*.
assert(Clock:clock s<>0/\shape_of val=One/\shape_of val=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)eqn:Tick.
- destruct Good as[->|(v& ->)];discriminate Run.
- rewrite fix_clock_evaluate in Run;fold en in Run;rewrite Body in Run;destruct(_&&_)%bool eqn:B in Run.
+apply andb_true_iff in B as(A&B);apply bool_decide_spec in A,B;apply N.eqb_neq in Tick;auto.
+destruct Good as[->|(v& ->)];discriminate Run. }
destruct Clock as(Tick&Sh&Shape).
assert(Enter:QJ.entry_call s(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt)
by(exists vs;auto).
assert(At:reached create_branch s(Yh guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time(Frame s en eq_refl Initial))as(Ok&Between&Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If YCq YsT Skip)after)
by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If YCq YsT Skip).
assert(Guard:exists w,eval after YCq=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after YCq)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v& ->)];discriminate Tail. }
destruct Guard as(w&G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then YsT else Skip,after))
by(exact(Yerm after YCq w YsT Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s YsT after)
by(pose proof(branch_run YCq YsT Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(YsT,after))as[[res|]z]eqn:Writes.
+injection Tail as<- <-;destruct Good as[Bad|(v&E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z(YcQ s z(strlit "dep"))eq_refl(Collision after z v Here Oa Empty Writes Pa))|discriminate].
+exfalso;exact(Y62 YsT eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v& ->)];[|exfalso;exact(Yio creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(Yq6 _ _ _ _ _ Tail)as(args&b&env&sh&value&z&A&L&B& ->).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Call))D L)as ->.
set(child:=set_locals env(dec_clock after))in*.
assert(Here:reached create_branch s(Yh guestFn_process_create_message)child)
by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(YEB _ _ _ _ _ Tail)))]).
pose proof(YaO _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,Ya s(strlit "msg")ptr ->Ya child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:Ya after(strlit "msg")ptr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(YP _ _(proj1 M)_ _ Call)in Lookup.
destruct(QbJ.Yd1 _ _ _ _ _ _ _ _ D Lookup)as(m& -> &ChildLocal&_).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z(YcQ s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep"))eq_refl(Create child z value Here B End ChildMsg(FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply YcJ;[discriminate|];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.







End Creation.

Lemma Yero {F}(s t:state 64 F)msg rv:
Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->
evaluate(YdI,s)=(Some(panSem.Return rv),t) ->eval s YK3=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 YqO),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YK3)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal YZt(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZt)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIq s _ 24 v V)as(m&Ptr&Read);unfold Ya in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as<-.
rewrite Cell in Read;injection Read as<-;exact(eq_sym G).
Qed.

Theorem Yerp {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):
mapped s ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->
evaluate(YdI,s)=(Some(panSem.Return rv),t) ->P s ->
(forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->
P mid/\(r=None ->Ya mid(strlit "out")packet)) ->
(forall post,reached YdI s YkP post ->evaluate(YkP,post)=(Some(panSem.Return rv),t) ->
Ya post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(Yero s t msg rv Msg Zero Run)as Guard.
set(sel:=If YK3 create_branch YJt).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 YqO)in Whole;change(evaluate(Seq sel YkP,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl(or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached YdI s YkP mid)by(rewrite(proj2 YqO);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl(or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live&O).
exact(Results mid At Whole(O eq_refl)Live).
Qed.
End Qb3o.

Module QR7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG Qaf Qaa Qac QU Qbv QeJ Qxr Qb36 QiD Qb38 QaA QaR QcW QbG QdN Qi1 Qar QrN Qtc QiC Qyk QfP Qcr Qbs Qf3 Qcl QaO Qbp Qad QJ Qaz QaC QY Qlz QiK QrW QaL Qcc QgE QZ Qby QaV Qaj Qa7 QQ Qab Qam Qae Qdu Qb39 QiI QT Qh4 Qb3n Qb3o QD9 Qzr Q77 QbI QbF QmW QsP QaF2 QaY Qauq QEg.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.

Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(YkF bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).


Definition Yerq msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
((child=Yh guestFn_account_deployable/\seed en packet stop) \/ (child=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->(child=Yh guestFn_account_deployable ->bridge mid packet stop) /\registered mid/\forall a,watch a ->memory mid a=memory en a.










Theorem Yerr msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,Yl t=Yl s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->Ybh start ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Yerq msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,QJ.entry_call route(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->
registered route ->registered last/\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s/\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T&W);split;[exact(Yf9 u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdI route create_branch route).
{ rewrite(proj2 YqO);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yero route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yh guestFn_account_deployable/\seed en packet stop) \/(p=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=Yh guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T(Reg&W).
destruct(Calls en mid p v packet stop Kind
ltac:(destruct Origin as(site&ls&ret&V&E&R&C&N&Hp&Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ At To)))))))))
(Yn _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next&R&K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(Yerp route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(Yern route packet P Fr Mr Out(fun s=>bridge s packet stop)mid r(fun u v=>FrameBridge u v packet stop)Ev Good I _ _ _).
+intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live)as(Next&Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(Ytf _ en z _(strlit "evm_empty")
(YqJ _ _ _ _ _(Yn _ _ _ _ _ _ Outer To)Empty)Ex).
+intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live)).
+intros en z v To Output E Ex((Tables&Catalog) &W).
destruct(Yerl en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)
as(T&C&K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output((Tables&Catalog) &W).
destruct(YeoT post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia)
(path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T&C&K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.









End Creation.
End QR7.

Module QdC.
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
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ Qa9 QeE Qah Qcr QrN Qh4 QiD QiK Qaz QaC QR7 QcI.
Definition Ybt {F}(s:state 64 F)log:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)).
Definition YbM(bs tx log bo arr:word64)floor:=
w2n bs+80<=w2n log/\w2n log+YJ<=w2n bo/\w2n bo+88<=w2n arr/\
w2n arr+128<=w2n tx/\w2n arr+128<=floor.

Lemma Yers {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:
YkF bo arr pl rows n bs(fun x=>x=ws)s ->
Yep8 bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->
Ybt s log/\YbM bs tx log bo arr floor.
Proof.
intros(_&All)(_&_&_&_&Geo&Sk&J&_).
destruct(All ws eq_refl)as(_&idxJ&_);destruct idxJ as(idx&hp&key&j&owner&tab&_&Key&Log&Cap&_&After&End&Gap&_).
rewrite Sk in Key;injection Key as<-;rewrite J in Log;injection Log as<-.
destruct Geo as[Buf[BsLo Tail]KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold YbM;repeat split;lia].
Qed.

Definition YUG(p:prog 64):=keeps_key(strlit "journal")Ydj p=true/\
keeps_key(strlit "journal_cap")Ydj p=true.

Lemma Ymb {F} p(s:state 64 F)q t log:
code s=Yi ->YUG p ->reached p s q t ->
Ybt s log ->Ybt t log.
Proof.
intros C(J&Cap)At(Name&Limit);split.
- rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C J At));exact Name.
- rewrite(proj2(Yak _ _(proj2(proj2 journal_globals_fixed))_ _ _ _ C Cap At));exact Limit.
Qed.
Lemma Yert {F} p(s t:state 64 F)r log:
code s=Yi ->YUG p ->evaluate(p,s)=(r,t) ->
Ybt s log ->Ybt t log.
Proof.
intros C(J&Cap)Ev(Name&Limit);split.
- rewrite(Yap _ _(proj2(proj1 journal_globals_fixed))(p,s)C J _ _ Ev);exact Name.
- rewrite(Yap _ _(proj2(proj2 journal_globals_fixed))(p,s)C Cap _ _ Ev);exact Limit.
Qed.
End QdC.

Module Q9R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybh s/\Ygq s ev/\YcV s bs pl rows n bo arr tx log builder msg fence first.
Import QEo Qoy Qcg Qyk QaR Qar.
Theorem Yeru {F}(s t:state 64 F)ev rec op fuel:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=Ya0 s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
Ya3 z ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold Yws in Static;destruct(Ygc op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Ys5 p en z ev rec fuel r Static M Fr(YhZ s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Q9R.

Module Q9S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QEo Qoy Qcg Qaqw.
Lemma Yerv {F}(s t:state 64 F)ev rec hp op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
Yo s hp ->w2n hp<=w2n Yz ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->
Ya3 z ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n Yz)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Theorem Yerw {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
Yo s hp ->w2n hp<=w2n Yz ->evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(Yerv s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(Ye3K b(Ya0 s(n2w b))z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Q9S.

Module Qb3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Theorem Yerx {F}(s t:state 64 F)ev rec hp r:
mapped s ->YH ev ->
Ya3 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YdDX,s)=(r,t) ->Yaf r ->
Ya3 t ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr(V&C&B&Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDY,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDa s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDc s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)32/\evaluate(YdDZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDb x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDd x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Ya3 u ev rec).
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Ys5 YdDZ u z ev rec 2 r calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as(St&Keys&Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YhZ z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yz)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qb3p.

Module Qb3q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF Qb3p QadG QdP QXx Qbg.
Definition Yery {F}(origin x:state 64 F)ev rec(hp:word 64):=
Ya3 x ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=w2n hp ->memory x a=memory origin a.
Lemma Yerz {F}(origin x y:state 64 F)ev rec hp:
Yy y=Yy x ->Yery origin x ev rec hp ->Yery origin y ev rec hp.
Proof.
intros Same(S&K&W);split;[exact(YhZ x y ev rec Same S)|split].
- intros k InK;rewrite(f_equal snd Same:globals y=globals x);exact(K k InK).
- intros a Low;rewrite(f_equal fst Same:memory y=memory x);exact(W a Low).
Qed.
Theorem Yes0 {F}(s t:state 64 F)ev rec hp r:
mapped s ->YH ev ->Yo s hp ->w2n hp<=w2n Yz ->Ya3 s ev rec ->
evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaW r ->Yery s t ev rec hp.
Proof.
intros M Fr Hp Hi St Run Flow;set(root:=Yh guestFn_op_calldataload)in*.
set(P:=fun x=>Yery s x ev rec hp).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y E _ _;exact(Yerz s x y ev rec hp E)).
assert(Join:forall x y,P x ->Yery x y ev rec hp ->P y).
{ intros x y(_&K&W)(Sy&Ky&Wy);exact(conj Sy(conj(fun k I=>eq_trans(Ky k I)(K k I))(fun a L=>eq_trans(Wy a L)(W a L)))). }
assert(Short:forall x y:state 64 F,Ye2W x ev rec y ->Yery x y ev rec hp).
{ intros x y(S&K&W);split;[exact S|split;[exact K|intros a Low;apply W;change(w2n Yz)with scratchStart in Hi;lia]]. }
refine(YdDT root s P Move _ _ _ _ M root QadG.calldata_load_checked s r t
(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+unfold ProofBatch0057.QadG.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:Yo x hp)by(unfold Yo;rewrite(proj1(proj2 L))by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(QadG.calldata_suffix_exits x z E)].
apply(Yerx x z ev rec hp(Some o)(path_mapped _ _ _ _ M At)Fr(proj1 L)Hx Hi E);destruct o;exact Good||contradiction.
+apply Short;exact(Ys5 q x z ev rec 2 out Chk(path_mapped _ _ _ _ M At)Fr(proj1 L)E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt out z At L Enter E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
refine(Yerz s x z ev rec hp _ L). exact(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z out(proj1 Mx)E).
+refine(YoW root s P Move YcH _ M 2 site f args Write Here).
intros site' g argv C H' x body ls rt out z At L Enter E Good.
apply(Join x z L),Short.
exact(YDi root s x ev rec M Fr site' g argv C H' x body ls rt out z At
(conj(proj1 L)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter E Good).
Qed.
End Qb3q.

Module Q92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QG QaU Qag Qaqy Q6j QVC QMU Qcg Qoy Qgw Qb3q QtZ Q9S Qwk Qae Qad.
Local Transparent dispatcher Yi.
Lemma Yes1:
(exists cost,Ygc(n2w 53)dispatcher=Some(cost,Some(Yld(strlit "op_calldataload")))) /\
lookup_code Yi(strlit "op_calldataload") (@nil(panSem.v 64))=Some(Yh guestFn_op_calldataload,(FEMPTY,One)).
Proof.
split;[vm_compute;eexists;reflexivity|].
unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>
assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Yes2 {F}(s t:state 64 F)ev rec hp:
eval s Yaq=Some(ValWord(n2w 53)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
Yo s hp ->w2n hp<=w2n Yz ->evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi;apply(Yerv s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r Run Good;set(en:=Ya0 s(n2w 53))in*;destruct Yes1 as(Route&Look).
apply(YyN en z _ _ _(fun x=>Yery s x ev rec hp)r Route Look eq_refl M
(fun x y=>Yerz s x y ev rec hp));[|exact Run|exact Good].
intros t' out Body Flow;apply(Yes0(set_locals FEMPTY(dec_clock en))t' ev rec hp out M Fr Hp Hi St Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End Q92.

Module Qu5.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QvX Qm0 Qpt Qrj QY QyU QUw.
Import asm.
Import Qxx Qy8 QU QaP QjK QCI Qak Qc0 QhR Qac QaU QaG.
Local Abbreviation guard_body:=(Yh guestFn_require_not_static).
Definition Yes3:exp 64:=panLang.Load One(Op Add[Ygk 112;panLang.Const(n2w 144)]).
Definition Yes4 {F}(s:state 64 F)ev msg flag:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memaddrs s(ev+n2w 112)%w/\Yj s ev 112=panSem.Word msg/\
memaddrs s(msg+n2w 144)%w/\Yj s msg 144=panSem.Word flag/\flag<>n2w 0.
Lemma Yes5 {F}(s:state 64 F)ev msg flag:
Yes4 s ev msg flag ->eval s Yes3=Some(ValWord flag).
Proof.
intros(Ev&D&M&Dm&Cell&NZ);pose proof(YeI s ev 112 msg Ev D M)as Read.
unfold Yes3;cbn[eval extra.OPT_MMAP];rewrite Read.
change(mem_load One(word_add msg(word_add(n2w 144)(n2w 0))) (memaddrs s)(memory s)(structs s)=Some(ValWord flag)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Ok|Bad];[unfold Yj in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma Yes6 {F}(s:state 64 F)ev msg flag:
Yes4 s ev msg flag ->
evaluate(guard_body,s)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 8))),empty_locals s) \/
evaluate(guard_body,s)=(Some Error,s).
Proof.
intros S;pose proof(Yes5 _ _ _ _ S)as Read;destruct S as(_&_&_&_&_&NZ).
assert(G:eval s(Cmp NotEqual Yes3(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
change guard_body with(Seq(If(Cmp NotEqual Yes3(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 8)))panLang.Skip)(panLang.Return(panLang.Const(n2w 0)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(eshapes s)(strlit "EvmErr"));[destruct(_&&_)%bool|];auto.
Qed.
Definition static_check:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma Yxk(f:mlstring)(body:prog 64):
FLOOKUP Yi f=Some([],(body,One)) ->lookup_code Yi f([]:list(panSem.v 64))=Some(body,(FEMPTY,One)).
Proof. unfold lookup_code;intros Fn;rewrite Fn;repeat match goal with|-context[bool_decide ?P]=>let B:=fresh in assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. Qed.
Theorem Yes7 {F}(s t:state 64 F)ev msg flag tail r:
code s=Yi ->Yes4 s ev msg flag ->evaluate(Seq static_check tail,s)=(r,t) ->Yaf r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Code Static Run Good;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn static_check)in Run;cbn[static_check evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:lookup_code Yi(strlit "require_not_static")([]:list(panSem.v 64))=Some(guard_body,(FEMPTY,One)))by(apply Yxk;vm_compute;reflexivity).
rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(Yes6(set_locals FEMPTY(dec_clock s))ev msg flag Static)as[R|R];rewrite R in Run;injection Run as<- <-;[split;reflexivity|contradiction].
Qed.
End Qu5.

Module Qb3r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qc0 Qbn Qaqc QUU QwY Qqm QaO Qcg.
Lemma Yes8 {F}(s t:state 64 F)ev rec parent base cap dst a e r:
YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
w2n base<=w2n dst ->w2n dst+32<=w2n base+32*w2n cap ->
eval s a=Some(ValWord dst) ->(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YKk s ev rec parent ->evaluate(panLang.Store a e,s)=(r,t) ->
YKk t ev rec parent/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word cap.
Proof.
intros Fr Fp Gap Above Ptr Cap Lo Hi A Width((Ev&C&Empty&Stack) &Bank&P)E.
destruct Stack as(b&h&c&fp&top&B&H&K&Size&Limit&Floor&Fit&T&FpKey&FL&FT&Top).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-.
destruct Bank as(b' &c' &top' &B&K&T' &Below&Apart).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-;rewrite T in T';injection T' as<-.
destruct(YLh a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
assert(Header:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia));auto].
split;[|split].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
exists base,h,cap,fp,top;rewrite(Header 8 ltac:(lia)),(Header 16 ltac:(lia)),(Header 232 ltac:(lia)),Gl;repeat split;try assumption;lia.
- exists base,cap,top;rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia)),Gl;auto 7.
- apply(holds_local _(memory s)(memory t));[|exact P];intros addr In.
pose proof(Ye0j parent ev rec addr Fp Gap Above In);apply Keep;unfold Ylw;lia.
Qed.
Lemma Yes9 {F}(s t:state 64 F)ev rec parent i j sp rv:
mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YKk s ev rec parent ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
YKk t ev rec parent.
Proof.
intros M Fr Fp Rec Above I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Yba(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeI s ev k v Ev);[apply(Ycf s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Yba(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Yba(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Yba(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdCR(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdCT s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdCS base sp i);set(pb:=YdCS base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdCR(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdCT s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRf _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRf _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcO _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcO _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCU base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdCU base sp j cap ev Gap Size Lj)as(LoB&HiB).
assert(Bound:forall k,w2n k<w2n sp ->w2n(YdCS base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YdCS;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct(Yes8 s6 u ev rec parent base cap pa _ _ None Fr Fp Rec Above Ptr Cap LoA(Bound i Li)A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB)Live WriteA)as(Lu&Pu&Cu).
destruct(Ybj _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yes8 u z ev rec parent base cap pb _ _ None Fr Fp Rec Above Pu Cu LoB(Bound j Lj)B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;exact Lz|discriminate End].
Qed.
End Qb3r.

Module Qb3s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qah Qcg Qaqc QHS Qaqd QGQ Qzm Qc4 Qb4.
Lemma YesA {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
YKk s ev rec parent ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->YKk t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ye0n(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(Ye0n(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(Ye1O u t ev rec parent hp nbytes r(YQ _ _ _ _ E M)Fr Fp Low Gap Above(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem YesB {F} b(s t:state 64 F)ev rec parent hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
YKk s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YKk t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(YbtH b Range)as L.
unfold routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtK b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
apply(Ye1K u t ev rec parent End);exact(YesA en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem YesC {F}(s t:state 64 F)ev rec parent hp b:
YdCe b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->YH parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->YKk s ev rec parent ->
evaluate(YA,s)=(None,t) ->YKk t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(Ye1M s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
set(en:=Ya0 s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YKk z ev rec parent).
{ intros z r Run Good;exact(YesB b en z ev rec parent hp r(conj A B)eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ye1K u t ev rec parent(f_equal(@Yy _)End)).
exact(Ye1L entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qb3s.

Module Qb3t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qad8 QDx Qpm QajJ QQ8 QGt Qaqc QHS Qb3r Qb3s Qc4 Qb4 Qzm Qtn Qu5.
Definition YesD:list N:=[85;93;240;245;255].
Definition YesE(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma YesF b:List.In b YesD ->exists f tail,
QQ8.routed_leaf b=Some(YesE f) /\
lookup_code Yi f([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with
| |- context[QQ8.routed_leaf 85]=>exists(strlit "op_sstore")
| |- context[QQ8.routed_leaf 93]=>exists(strlit "op_tstore")
| |- context[QQ8.routed_leaf 240]=>exists(strlit "op_create")
| |- context[QQ8.routed_leaf 245]=>exists(strlit "op_create2")
| |- context[QQ8.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply Yxk;vm_compute;reflexivity].
Qed.
Theorem YesG {F} b(s t:state 64 F)ev msg flag r:
List.In b YesD ->Ya s(strlit "op")(n2w b) ->code s=Yi ->
Yes4 s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Byte Op Code Static Run Good;destruct(YesF b Byte)as(fn&tail&L&Fn).
unfold QQ8.routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s Op)as(_&Path&_);rewrite Path in Run.
unfold YesE in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in*.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as<- <-;contradiction].
- destruct(Yes7 en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as<- <-;destruct(Yes7 en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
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
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import asm.
Import panLang.
Import Qak QaK QmT Qye Qbe Qdh Qpk QZ QaG Qh0 Qat QaE Qcm Qb4 Qc4.
Import lemmas.
Import Qbf Qqn QaP QbL QaD Qc7 QRR Qu5.
Local Opaque Yi evaluate dispatcher.

Lemma YesH f args tail params b sh:
FLOOKUP Yi f=Some(params,(b,sh)) ->YdAT b ->
YdAT(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I||reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.

Lemma YesI k sh e tail:YdAT tail ->YdAT(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I||reflexivity].
lazymatch goal with|-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;
destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.

Definition YesJ(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma YesK {F}(s t:state 64 F)r:code s=Yi ->evaluate(static_check,s)=(r,t) ->
Yl t=Yl s/\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@YB9 F _(fun x:state 64 F=>x)YesJ _ static_check ltac:(vm_compute;reflexivity)s t r C Run).
Unshelve.
intros f H;unfold YesJ in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP Yi(strlit "require_not_static")=Some([],(Yh guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exact(@YB9 F _(fun x:state 64 F=>x)(fun _=>false)
ltac:(intros f H;discriminate H) (Yh guestFn_require_not_static)eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.

Lemma YesL tail:YdAT tail ->YdAT(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(YesK s u r C Guard)as(Same&Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _(Bad _ eq_refl))].
- assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(Yba(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yl u)(Yba(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.

Fixpoint rejection_check(fuel:nat)(p:prog 64):bool:=
if YdAV p then true else match fuel with O=>false|S d=>
match p with
|Dec _ _ _ tail=>rejection_check d tail
|Seq(Call(Some(None,None))f args)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)then rejection_check d tail
else match FLOOKUP Yi f with Some(_,(b,_))=>rejection_check d b|None=>false end
|_=>false end end.

Local Opaque YdAV YdAT.
Lemma YesM fuel p:rejection_check fuel p=true ->YdAT p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if YdAV p then true else false)=true ->YdAT p).
destruct(YdAV p)eqn:First;[intros _;exact(YdAW p First)|discriminate].
- cbn[rejection_check];destruct(YdAV p)eqn:First;[intros _;exact(YdAW p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply YesI;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _*option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _&&_)%bool eqn:G.
+apply andb_true_iff in G as(Name&Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply YesL;now apply IH|discriminate Args].
+destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(YesH _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.

Definition YesN(op:word 64):=match Ygc op dispatcher with
|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma YesO {F}(s t:state 64 F)op r:
YesN op=true ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
Yl t=Yl s.
Proof.
intros Check Arg C Zero Run;unfold YesN in Check;destruct(Ygc op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(Yk4 _ _ _ R s Arg)as(_&Eq&_);rewrite Eq in Run.
pose proof(YesM 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End Qb3u.

Module Qb3v.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdP Qbg Qas QdX QXx Qn5 QakH Qyr.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yed x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:
mapped start ->YH ev ->
forall site f args,YcH f=true ->YN site f args ->YcE root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAc x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Ydg8 x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ydg9(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdgA(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Lemma YesP(leaf:prog 64->bool)fuel:
mapped start ->YH ev ->
(forall p,leaf p=true ->YdW root start P p) ->
forall p,YeR(fun q=>leaf q||Yef(effect_function YcH fuel)q)
(YEy(effect_function YcH fuel))p=true ->YdW root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdgB x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(YdDT root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(YqG q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(YoW root start P T YcH(indexed_stack_writer M Fr)M fuel site f args Write Here).
Qed.
End Regions.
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
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdP Qbg Qas QdX QXx Qn5 QakH Qyr QQZ Qqn Qba QwW Qd4 Qb3v Qkw QqE QSW Qlc QhY Qfv.
Lemma YesQ {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:
YrE f=Some cost ->mapped s ->YH ev ->YN site f args ->
forall p ls rt r z,Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
Yed z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YrE in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Ix).
set(cont:=set_var(strlit "masked")v(set_locals(locals s)z)).
assert(At:YxA s cont(strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(YZz s cont(strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(YwW(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qb3w.

Module QH5.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdP Qas QdX QXx Qn5 QakH Qyr QQZ Qqn Qba QwW Qd4 Qb3v Qb3w Qbg QJa.
Fixpoint leading_pops(p:prog 64):N:=
match p with DecCall _ _ f _ q=>match YrE f with Some cost=>cost+leading_pops q|None=>0 end
|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0
|Dec _ _ _ q=>leading_pops q
|_=>0 end.
Lemma YesR {F}(s:state 64 F)ev:Ygq s ev ->YcMF s ev.
Proof. intros(base&h&cap&fp&top&_&H&C&Le&Sz&_);unfold YcMF,Ybi;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P(s:state 64 F):=Yed s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma YesS p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybi s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->Yaf r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybi st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;
pose proof(IHp en last o M Fr(YjU st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Tail Flow)as Out;
match goal with|- P ?dst=>exact(YjU last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(Ydk _(YbQ 3)a R st u o(proj1 M)A)as Same;
pose proof(YQ _ _ _ _ A M)as Mu;
pose proof(YdgB st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A)Live)as Lu;
assert(H:Ybi u ev 16=Ybi st ev 16)by(unfold Ybi,Yj;now rewrite(f_equal fst Same:memory u=memory st));
destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YrE m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yaf o ->P u).
{ exact(YesQ site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:YxA st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMJ st cont m m0 l ev cost Price M Fr(proj1(proj1 Live)) (YesR st ev(proj2(proj2(proj2(proj1 Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(YjU u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YQ _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(YjU last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(YjU u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Flow))end.
Qed.
End Prefix.
End QH5.

Module Qb3x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qn5 Qlc.
Lemma YesT {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:
YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width((V&C&B&Stack) &G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YLh a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YRY s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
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
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU.
Definition jump_body(conditional:bool):prog 64:=Yh(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) &&bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydr(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaG jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:YeR(fun q=>jump_dest_write q||Yef(effect_function YcH 2)q)(YEy(effect_function YcH 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(Yfn(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with|-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with|-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W&D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _|- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import Qn5 Qb3x Qb3v.
Theorem YesU {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(jump_body conditional,s)=(r,t) ->YaW r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(YesP _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YesT x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr(Ydx x _ ev 0 Ev)_ Live E).
exact(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qb3y.

Module Qb3z.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QS6 QgD QcN Qas Qbt QzR Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qg6 Qbd QM8 QiM Qoh Qbb Qcl QeI Q1c QaI Qfv QgL QajE Qbz Qajo QacB QakG QdH Qbj QdB.
Lemma YesV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yo s hp ->Yo t hp ->Yet s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P((Rt&Cache&Idx) &Handles)Keys D B Keep.
pose proof Rt as(h&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
unfold Yo in H;rewrite Pin in H;injection H as<-.
split;[split;[apply(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(Ydg7 s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j Off;unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
Qed.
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
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ.


Import QdX QdH Qbj Qrn QaI QhE Qb8 Qwk.
Example calldata_end_checked:Yef(effect_function YcH 2)YdDZ=true.
Proof. vm_compute;reflexivity. Qed.
Import Qn5 Qb3z Qfv.
Theorem YesW {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YdDX,s)=(r,t) ->Yaf r ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V&C&B&Stack) &Ix).
pose proof Ix as((G&_) &_).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDY,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDa s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDc s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)32/\evaluate(YdDZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDb x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDd x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(YesV s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold Yo;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(YqG YdDZ u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdgB z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qb40.

Module Qb41.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ.


Import QdX QdH Qbj Qrn QaI QhE Qb8 Qwk Qa0 QadE QadD QadF QRl QdP Ql5.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=YdDX)then true else false.
Local Definition data_leaf p:=chosen_calldata p||Yef(effect_function YcH 2)p.
Local Definition data_call:=YEy(effect_function YcH 2).
Lemma calldata_load_checked:YeR data_leaf data_call(Yh guestFn_op_calldataload)=true.
Proof.
cbn[Yh guestFn_op_calldataload body];apply YdDf;[vm_compute;reflexivity|apply YdDg].
- apply YdDe;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YdDh,YdDf;[vm_compute;reflexivity|].
change(YeR data_leaf data_call YdDX=true);apply YdDe;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdDX,s)<>(None,t).
Proof.
intro E;unfold YdDX in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YbUI _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUI _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya4 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUI _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yaoy p eq_refl u z3 E4)end.
Qed.
Import Qn5 Qb40 Qb3v.
Theorem YesX {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaW r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=Yh guestFn_op_calldataload)in*.
refine(YesP prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YesW x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good||contradiction.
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
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 Q6j QadG QadH QIf Qtn QadI Qb3y Qb41 Qaqz QakP QVw Qn5.
Theorem YesY {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
YdDo b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YA,s)=(None,t) ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(YdgV s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(YdgS s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya0 s(n2w b))in*.
pose proof(YjU s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold YdDn in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(Ye3l en z(n2w 53)(strlit "op_calldataload")(Yh guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YesX entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjU en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye3l en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YesU false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjU en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye3l en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YesU true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjU en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb42.

Module QoH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 Q6j QadG QadH QIf Qtn QadI Qb3y Qb41 Qaqz QakP QVw Qn5 Qb42 Qaqo Qaqu QH5 Qba.
Definition YesZ(p:prog 64):option(mlstring*list(exp 64)):=
match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args)else None|_=>None end.
Lemma Yesa p f args:YesZ p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[YesZ];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with|-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate]end|match goal with|-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition Yesb(p:prog 64):N:=
match YesZ p with Some(f,_)=>match FLOOKUP Yi f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma Yesc {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
Ybi en ev 16<Yesb p ->mapped en ->YH ev ->Yed en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->Yaf r ->Yed z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold Yesb in Short;destruct(YesZ p)as[[f args]|]eqn:Shape;[apply Yesa in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->Yed u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(YesS ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YjU en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YjU u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YjU u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count(p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>Yesb p end.
Lemma Yesd {F}p:forall(en z:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first,
Ybi en ev 16<nested_operand_count p ->mapped en ->YH ev ->Yed en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->Yaf r ->Yed z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;
try solve[eapply Yesc;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr(YjU en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Tail Good)as Out.
eapply(YjU u);[reflexivity|exact Out].
Qed.
Definition YtP(op:word 64):N:=
match Ygc op dispatcher with Some(_,Some leaf)=>
match YesZ leaf with Some(f,_)=>match FLOOKUP Yi f with
|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem Yese {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
Ybi s ev 16<YtP op ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YA,s)=(None,t) ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold YtP in Short.
destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(YesZ leaf)as[[f args]|]eqn:Name;[apply Yesa in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(YdgS s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=Ya0 s op)in*.
destruct(Yk4 _ _ _ Route en eq_refl)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases(Ybi s ev 16)(leading_pops p))as[Direct|Rest].
- exact(YesS ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YjU s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Direct Body).
- assert(Forward:Ybi s ev 16<nested_operand_count p)by lia;exact(Yesd p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr(YjU s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YjU u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YjU u);[reflexivity|exact(Kept Good)].
Qed.
End QoH.

Module Qb43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QH5 QoH Qcg QQZ Qqn Qba QQ QG Qac Qbg Qag QJ Qaf QT QN Qaa QZ Qap QaU Qbm Qsg QaJ Qam Qeo Qd4 QwW Qao QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya3 s ev rec.
Hypothesis Data:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,YrE f=Some cost ->mapped s ->YH ev ->YN site f args ->
forall p ls rt r z,P s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Local Lemma Same(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yy F)E)). Qed.
Lemma Yesf p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybi s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->Yaf r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybi st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;
pose proof(IHp en last o M Fr(Same st en eq_refl Live)Short Tail Flow)as Out;
match goal with|- P ?dst=>exact(Same last dst eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(Ydk _(YbQ 3)a R st u o(proj1 M)A)as Eq;
pose proof(YQ _ _ _ _ A M)as Mu;
pose proof(Data st u Eq Live)as Lu;
assert(H:Ybi u ev 16=Ybi st ev 16)by(unfold Ybi,Yj;now rewrite(f_equal fst Eq:memory u=memory st));
destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YrE m0)as[cost|]eqn:Price in Short;[|lia].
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
assert(At:YxA st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMJ st cont m m0 l ev cost Price M Fr(proj1(Stack st Live)) (YesR st ev(proj2(proj2(proj2(Stack st Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YQ _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl(Kept Flow))end.
Qed.
Lemma Yesg(en z:state 64 F)p r:
Ybi en ev 16<Yesb p ->mapped en ->YH ev ->P en ->
evaluate(p,en)=(r,z) ->Yaf r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold Yesb in Short;destruct(YesZ p)as[[f args]|]eqn:Shape;[apply Yesa in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->P u)by(exact(Yesf p entry u _ M Fr(Same en entry eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma Yesh p:forall(en z:state 64 F)r,
Ybi en ev 16<nested_operand_count p ->mapped en ->YH ev ->P en ->
evaluate(p,en)=(r,z) ->Yaf r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;
try solve[eapply Yesg;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u o Short M Fr(Same en entry eq_refl Live)Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem Yesi(s t:state 64 F)op r:
Ybi s ev 16<YtP op ->Ya s(strlit "op")op ->mapped s ->YH ev ->P s ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold YtP in Short.
destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(YesZ leaf)as[[f args]|]eqn:Name;[apply Yesa in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(Yk4 _ _ _ Route s Op)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code s=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yaf(Some o) ->P u).
{ destruct(N.lt_ge_cases(Ybi s ev 16)(leading_pops p))as[Direct|Rest].
- exact(Yesf p entry u _ M Fr(Same s entry eq_refl Live)Direct Body).
- assert(Forward:Ybi s ev 16<nested_operand_count p)by lia;exact(Yesh p entry u _ Forward M Fr(Same s entry eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End Qb43.

Module Qi5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdP Qbg Qas QdX QXx Qn5 QakH Qyr QQZ Qqn Qba QwW Qd4 Qb3v Qkw QqE QSW Qlc QhY Qfv Qb43 QEo QVC QMU Qoy QoH QkF.
Lemma Yesj {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:
YrE f=Some cost ->mapped s ->YH ev ->YN site f args ->
forall p ls rt r z,YPQ origin s ev rec ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
YPQ origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YrE in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(YDi site s origin ev rec M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Keys&Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(YwW(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.

Definition YtV {F}(s:state 64 F)(op:word 8):=
exists ev,YF s ev/\Ybi s ev 16<YtP(w2w op).
Theorem Yesk {F}(s t:state 64 F)ev rec(op:word 8):
YtV s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other&Active&Short)Fetch M Fr Low Gap St.
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
apply(Ye3d s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=Ya0 s(w2w op))in*.
refine(Yesi ev rec(fun x=>YPQ s x ev rec) (fun x H=>proj1 H)
(fun x y=>Ye3W s x y ev rec)_ en z(w2w op)r Short eq_refl M Fr
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
intros site x;exact(Yesj s site x ev rec).
Qed.
End Qi5.

Module Qb44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 Q6j QadG QadH QIf Qtn QadI Qb3y Qb41 Qaqz QakP QVw Qn5 Qb42 Qaqo Qaqu.
Definition Yesl b:=((b=?231)||(b=?232))||YdDn b.
Theorem Yesm {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
Yesl b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YA,s)=(None,t) ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(YesY s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold YdDo;now rewrite Old)Fetch M Fr Low Gap Live Call)].
apply(YdgS s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya0 s(n2w b))in*.
pose proof(YjU s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(Ye3l en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye2t entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjU en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye3l en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye3H entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YjU en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb44.

Module Qb45.
Import Base.
Import words.
Import QoH Qb44 Qtn Qbm.
Open Scope N_scope.
 
Definition check_operands:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition Yesn(b:N):bool:=
if List.existsb(Nat.eqb(N.to_nat b))check_operands then
(0<? YtP(n2w b)) ||Yesl b|| (b=?71) || (b=?74)
else Yesl b||YdDO b.
Example empty_operand_alphabet:forallb(fun i=>Yesn(N.of_nat i))Yzz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeso(b:word 8):YtP(w2w b)=0 ->Yesl(w2n b)=false ->
YdDO(w2n b)=false ->w2n b=71 \/w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold Yesn in All;change(YtP(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _)in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold Yzz;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb45.

Module Qcu.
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
Import Qcg Qoy Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QCs.
Definition Ycj {F}(s:state 64 F):=exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya3 s ev rec.
Definition Yesp(op:word 8):=Yws YcH 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=YFl conditional) \/exists exchange,w2n op=YKz exchange.
Import QRR Qak QVC Qu5 Qb3t Qb3u.
Definition Yuc {F}(s:state 64 F)(op:word 8):=
(YesN(w2w op)=true/\eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0))) \/
(List.In(w2n op)YesD/\exists owner msg flag,Yes4 s owner msg flag).
Import Qi5.
Definition YeJ {F}(s:state 64 F)(op:word 8):=Yesp op \/Yuc s op \/YtV s op.

Import Qb45 Qb44 QoH Qtn Qzm QadI Qba.
Theorem Yesq {F}(s:state 64 F)(op:word 8)ev:
~YeJ s op ->YF s ev ->
YtP(w2w op)<=Ybi s ev 16/\
(Ybi s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:YtP(w2w op)<=Ybi s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:YtP(w2w op)=0)by lia.
destruct(Yesl(w2n op))eqn:E.
- unfold Yesl,YdDn in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold Yesp.
destruct E as[[A|A]|[[A|A]|A]].
+right;right;right;right;right;exists false;exact A.
+right;right;right;right;right;exists true;exact A.
+right;right;right;left;exact A.
+right;right;right;right;left;exists false;exact A.
+right;right;right;right;left;exists true;exact A.
- destruct(YdDO(w2n op))eqn:S.
+exfalso;apply No;left;unfold YdDO,YdCe in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold Yesp;tauto.
+destruct(Yeso op P E S)as[A|A];cbn;auto.
Qed.

Lemma Yesr {F}(s t:state 64 F)ev rec(op:word 8):
Yuc s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(Ye3d s t ev rec(w2w op)Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:Yl z=Yl s).
{ destruct Check as[(Pop&Zero)|(Byte&owner&msg&flag&Static)].
- exact(YesO(Ya0 s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YesG(w2n op)(Ya0 s(w2w op))z owner msg flag r Byte eq_refl(proj1 M)Static Run Good)). }
apply(Ye3W s s z ev rec);[exact(f_equal(@Yy F)Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.

Theorem YFu {F}(a out:state 64 F)ev rec hp(op:word 8):
YeJ a op ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 a ev rec ->Yo a hp ->w2n hp<=w2n Yz ->
evaluate(YA,a)=(None,out) ->
Ya3 out ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\
forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional&Byte)|(exchange&Byte)]]]]]|[Early|Short]].
- destruct(Yeru a out ev rec(w2w op)3 Static Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- exact(Yerw a out ev rec hp(w2n op)Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(Ye3e a out ev rec(w2n op)Range Fetch Ma
Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(Yes2 a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye3k conditional a out ev rec Fetch Ma
Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye3r exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- destruct(Yesr a out ev rec op Early Fetch Ma
Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
- destruct(Yesk a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yz)with scratchStart in Max;lia]].
Qed.

Theorem Yess {F}(s t:state 64 F)rv lower(G:state 64 F->Prop):
let L:=fun u=>G u/\Ycj u in
mapped s ->L s ->(forall x y,Yl y=Yl x ->G x ->G y) ->
(forall x,G x ->exists hp,Yo x hp/\w2n hp<=w2n Yz) ->
(forall x y hp,reached driver s YA x ->evaluate(YA,x)=(None,y) ->Yo x hp ->
(forall k,List.In k Yiy ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya3(Yl y)ev rec);now rewrite E]]]]. }
apply(YdCM L G s t rv lower Lf Gf Start(proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(YbMU driver s x y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- destruct(Finish _ _ Site Done End Time(Lf _ _ Frame Before))as(R& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+intro On;destruct(YeQ _ On)as(w&Guard&Pos&_).
pose proof(YcJ x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybm(Ya5 x)pc)in*.
pose proof(Lf x a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(YeJ a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St). destruct(Heap a Ga)as(hp&H&Max).
assert(Lift:Ya3 out ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YFu a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S&K&W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qcu.

Module Q5Z.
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
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yest(s t:state 64 F):=reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Lemma Yesu(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(Ypc,s)=(None,t) ->Yest s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Ypc=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(Ypc,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YNS _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition Yesv(s:state 64 F)lower:=
(forall ep,evaluate(Qd1.epilogue_call,s)=(None,ep) ->
eval s(Yba(strlit "ev")160)<>Some(ValWord(n2w 0)) ->
~(exists w,eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->
lower<=clock ep ->Yest s ep) /\
(forall en res z,reached Ybv s Qcx.finish_body en ->Yaf res ->
evaluate(Qcx.finish_body,en)=(res,z) ->lower<=clock z ->Yest en z) /\
(forall h last exn,reached Ybv s Yw5 h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(Yw5,h)=(None,last) ->lower<=clock last ->Yest h last).
Theorem Yesw(s t:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ya s(strlit "done")(n2w 1) ->
evaluate(Ybv,s)=(None,t) ->lower<=clock t ->Yesv s lower ->Yest s t.
Proof.
intros M Owned Room Done Exec Cut(Rollback&Finish&Catch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,Yest x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached Ybv s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(YaO _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybv s YHJ s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If YzR YHJ panLang.Skip)s YHJ s);
exact(branch_run _ _ _ _ _ On). }
change(evaluate(If YzR YHJ panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(Ya4 _ _ _ _ Run)as(x&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Rest)as(ep&Epi&Choice).
assert(E:G ep).
{ destruct(classic(eval s(Yba(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep(YdDw s ep C Clean Epi)L).
- destruct(classic(exists w,eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w&Snap&Count)|Changes].
+exact(Transfer s ep(YdEB s ep w C Snap Count Epi)L).
+apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached Ybv s YYE ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold YYE in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep YkW)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run YkW Ypc YfL ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(Yesu ep t(path_mapped _ _ _ _ M Path)Owned Room Choice)E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(YbMQ _ _ _ _ _ _ _ _ Arm Choice)as(v&u& [= <-] &Invoke&Body& ->).
destruct(YdDv _ _ _ _(YP _ _ C _ _ Invoke)Invoke Body)as(en&Here&Entry& [(rv&z&Ret&Exit)|(exn&z&Throw&h&last&Caught&H&Err&Hand&End)]).
+apply(Transfer z(YcQ ep u(strlit "err2"))Exit).
exact(Pass en z(Finish en(Some(panSem.Return rv))z Here Logic.I Ret(Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+apply(Transfer last(YcQ ep u(strlit "err2"))End).
apply(Pass h last(Catch h last exn Caught Err Hand(Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en(Some(Exception(strlit "EvmErr")exn))z Here eq_refl Throw(Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Q5Z.

Module Qb46.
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

Import Qbj Qbb Qbd Qbt QcF QaW Qa5 QaR Qn6 QkI Qj5 QiC QayZ Qd5 QRc Qaxj Qje QdV Qdc Qd7.
Theorem Yesx {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YF8 s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcM s hp dir parts records zones ->
Yv1 dir records zones floor ->forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->w2n arr+128<=w2n(Yx ix) ->
forall b len,YZ ix b len ->forall a,YB b len a ->memory t a=memory s a) ->
Yl8 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway)
(Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybe s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }
pose proof(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact(YkD s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeOA s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Cold;right;left.
unfold YB;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(YeOA s t hp top index Ready Grow Dom Byte(fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem Yesy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YF8 s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcM s hp dir parts records zones ->
forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->
forall b len,YZ ix b len ->forall a,YB b len a ->memory t a=memory s a) ->
Yl8 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(Yesx s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm
M Cat L Keep Stop Grow Accounts Key Dom Byte(fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem Yesz {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:
mapped s ->Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YF8 s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcM s hp dir parts records zones ->
forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->
forall b len,YZ ix b len ->forall a,YB b len a ->memory t a=memory s a) ->
Yl8 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(Yesy s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Pieces Ix).
unfold Yo;rewrite Keys;exact(proj1 Layout).
Qed.
End Qb46.

Module Qb47.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb46 QcJ QRc QayZ QaI Qbj QaR Qdf Qes QdV Qad QbA Qas QiD QbR Qae QQ Qd5 QaO Qaq Qbb Qbt Qbs Qbd QaW QaA QY Qap Qcr QN.
Open Scope N_scope.

Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:=
(List.Forall2(YaR s bs)(block_rows++[YaF])os/\
List.Forall2(YaR s tx)tx_rows fs/\List.Forall2(YaR s msg)message_access_rows warm).
Definition Yet0(a:word 64):=
(exists os fs warm,bound os fs warm/\w2n bs+80<=w2n hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\YcY s hp owns((os++fs)++warm) /\
Yh9 bs tx msg((os++fs)++warm)a) \/
(exists parts records zones b len,YcM s hp dir parts records zones/\
Yeo s hp dir parts records zones b len/\YB b len a) \/
(exists ix b len,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) /\
YaB s hp ix/\YZ ix b len/\YB b len a).

Lemma Yet1 a:Yet0 a ->w2n a+8<=w2n hp.
Proof.
intros[(os&fs&ws&_&B&T&H&Group&Cell)|[(ps&rs&zs&b&len&D&P&C)|(ix&b&len&Name&R&S&C)]].
- destruct Cell as[C|[C|[C|(r&b&len&In&S&C)]]];unfold YB in C;try lia.
destruct(proj1 Group r In)as((Low&_&Str&Ready) &_).
pose proof(YcA _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(Ync _ _ _ _ _ _ D b len P);unfold YB in C;lia.
- pose proof(Yda s hp ix b len R S);unfold YB in C;lia.
Qed.

Theorem Yet2(t:state 64 F)pl rows n bo arr log buf ws floor packet bytes top:
mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yet0 a ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Group&Catalog)Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h&os&fs&warm&L).
assert(H:Yo s h)by exact(proj1 L).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
change(YF8 s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
assert(W:forall os fs warm,bound os fs warm ->YcY s hp owns((os++fs)++warm) ->forall a,Yh9 bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat(split;[lia|]);exact(conj G C). }
split.
- destruct(Yzg s bs tx msg fence first hp owns Group H)as(os' &fs' &w' &B&T&A&Gr' &Recover).
exact(Recover t top Stop Al Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(W _ _ _(conj B(conj T A))Gr')).
- refine(Yesy s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm
M Catalog L _ Stop(proj1 Grow) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[B|[T|[Msg|(r&b&len&In&S&C)]]];apply(W _ _ _(conj Block(conj Tx Warm))Gr);unfold Yh9;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qb47.

Module QqP.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qaq Qbt QcF QaI QaA Qbj QgG Qaz Qbc QkZ.
Lemma Yka bs pl rows n bo arr tx log builder msg_fence first:
YS bs pl rows n bo arr tx log builder msg_fence first(n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma Yet3 {F}(s:state 64 F)hp r(bs:word 64)base len:
Ybe s hp r ->YZ r base len ->
YU(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base&Width&Wide&Rep)Seg Sep.
destruct(YcA s hp _ _ _ _ Rep Base Wide base len Seg)as(Low&Pos&_).
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma Yet4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

Yam s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(Yka bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(Yet3 s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End QqP.

Module Qb48.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb46 Qb47 QcJ QqP QRc Qdc Qd5 QayZ Qa5 QaO Qmt Qd7 Qdf QiC Qje QQ Qae Qr6 QiI QaR Qbd Qad Qbs Qac Qap Qbb QdV QbA Qbj QbR QaI Qaq.
Open Scope N_scope.
Theorem Yet5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:
mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n Yz ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(G&Cat)Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp&old&fresh&warm&L).
change(YF8 s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,YcY s hp owns items ->
forall a,Yh9 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YB in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yet3 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base&_&Str&Live).
pose proof(YcA s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:Y7 s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(Yzg s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yesx s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs D Floors b len Piece a C.
pose proof(Ync _ _ _ _ _ _ D b len Piece);destruct D as(_&_&_&_&_&Lists).
pose proof(YuU s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold YB in C;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Yda s hp ix b len Ready Seg).
apply Words;unfold YB in C;lia.
Qed.
End Qb48.

Module Qb49.
Import Base.
Import words.
Import string.
Import mlstring.
Import Qeo QeF.
Open Scope N_scope.
Definition blob_effect f:=YcH f||bool_decide(f=strlit "calculate_blob_gas_price").
Example Yet6:Yws blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb49.

Module Qo2.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qa9c.
Fixpoint primitive_evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>primitive_evm_error_free allow a&&primitive_evm_error_free allow b
|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q
|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f&&primitive_evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma Yke {F} allow: (forall f,allow f=true ->@Y83 F f) ->
forall p,primitive_evm_error_free allow p=true ->@YDu F p.
Proof.
intros Env p;induction p;intro B;cbn[primitive_evm_error_free]in B.
all:try solve[intros s t err C;exact(YbNa(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply YbNd;auto|apply YbNf;auto|apply YbNk|apply YbNl].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNc;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNe;auto].
all:try solve[apply YbNj;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNg;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YbNh;auto|apply YbNi;auto].
Qed.
Fixpoint primitive_evm_safe_callee(fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP Yi name with
|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma YjP {F} fuel name:primitive_evm_safe_callee fuel name=true ->@Y83 F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[primitive_evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(Yke _(fun f=>IH f)b H).
Qed.

Import QuC.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)YrA=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yet7 {F}:@YDu F YrA.
Proof. exact(Yke _(YjP 11)_ blob_cannot_raise_evm). Qed.
End Qo2.

Module Qiu.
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
Import Qam QU QJ QT QN QaD QQ Qac QDS QXd Qyl Qdt Qbm QaJ QaX Qf5 QAM Qaa QdQ Qb4.
Local Opaque evaluate Yi.
Lemma Yet8 {F} root(start s z:state 64 F)op ret:
op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->
reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(Yh(Yaz op))en/\
Yl en=Yl s/\evaluate(Yh(Yaz op),en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygc(n2w op)dispatcher=Some(n,Some(handler_leaf(YYy op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YFy _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yk4 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yql _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(YYy op)=Some([], (Yh(Yaz op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(YYy op)[](Yh(Yaz op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.

Lemma Yet9 {F} kind f args(s t:state 64 F) :
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma YiO {F} root(start s t:state 64 F)op:
code s=Yi ->reached root start YA s ->eval s Yaq=Some(ValWord op) ->
evaluate(YA,s)=(None,t) ->reached root start dispatcher(Ya0 s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY|+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(Yet9 _ _ _ s t E). }
assert(Enter:QJ.entry_call s(strlit "op_dispatch")[Yaq]dispatcher(FEMPTY|+ (strlit "op",ValWord op))One).
{ exists[ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End Qiu.

Module Qb4A.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QuC Qxa QdJ Qjp QdE QhQ QQ QG QN QT Qaj Qau QJ Qad Qae.
Import Parameters.
Import QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qd4 Qcg Qa3 Qo2 Qiu QY Qap QZ Qbn Qbw Qab Qaa Qac Qag Qak Qat Qam QU Qah ProtectedGlobal QaF QaJ QaX Qaf QaU Qbm Qas Qb4 QaP Qbx Qch Qao.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Definition YetA {F}(initial:state 64 F)lo:=forall en t rv,
reached QG.entry_call initial YrA en ->
evaluate(YrA,en)=(Some(panSem.Return rv),t) ->
forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)YrA)
(YP5++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YetB {F}(initial s t:state 64 F)ev rec lo:
mapped initial ->reached QG.entry_call initial YA s ->YetA initial lo ->lo<=scratchStart ->
eval s Yaq=Some(ValWord(n2w 74)) ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 s ev rec ->evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye3c s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiO _ initial s t(n2w 74)(proj1 Ms)Site Fetch Call)as At.
set(P:=fun x=>Ye3a s x ev rec lo).
intros z r Run Good.
refine(YdAG QG.entry_call initial P
(fun x y D _ _=>Ye3b s x y ev rec lo D)blob_effect _ M 3(n2w 74)
(Ya0 s(n2w 74))z r Yet6 eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args Check Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(YDi QG.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrA,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached QG.entry_call initial YrA en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yet7 en u ex(proj1 Mx)Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(YP5++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->
FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _)blob_catalog_keys k I)as Checked.
exact(YbG k _(Ybx k 10)_ Checked en u _(proj1 Mx)Body). }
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
End Qb4A.

Module Qb4B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcu QcJ Q5Z QaJ QaX Qap QQ Qcg Qoy Q9R Q9S QMU QtZ Q92 Qae Qad Qbp Qaa Qao QaA QY Qac.
Open Scope N_scope.

Theorem YetC {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->Yo a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a ->
(forall k,List.In k Yiy ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(YgG a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_&_&Limit);pose proof(Before x W);apply Words;lia.
Qed.

Theorem YetD {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->Yo a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(YA,a)=(None,out) ->
(forall k,List.In k Yiy ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YetC;eassumption.
Qed.
End Qb4B.

Module RegisteredStackPhrase.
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
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YetE(s:state 64 F):=reg s/\ Ya3 s ev rec/\
forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:Yl t=Yl s ->
YetE s ->YetE t.
Proof.
intros Frame(R&St&W);split;[exact(Yf9 s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(YhZ s t ev rec);[exact(f_equal(@Yy F)Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem YetF stmt s t o fuel:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YetE s ->evaluate(stmt,s)=(o,t) ->YaW o ->YetE t.
Proof.
intros Check M Fr Owned Room Before(R&St&W)Run Flow.
destruct(Ys5 stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1&Keys&Low).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YetC s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M Ptr Owned Room Before Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low p(N.le_trans _ _ _ B Max))R)as(R1&W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.

Module Qb4C.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq.
Open Scope N_scope.
Import QtN.

 
Definition YQP(lo:N)(prior:list table_instance):=forall p,Yf1 prior p ->lo<=w2n p.

Lemma YetG lo:YQP lo[].
Proof. intros p(src&I&_);destruct I. Qed.




Lemma YetH lo prior fresh:
YQP lo prior ->lo<=w2n(Yx fresh) ->YQP lo(fresh::prior).
Proof.
intros Fl Lo p(src&I&A&B);destruct I as[<-|I];[rewrite<-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.

 
End Qb4C.

Module Qxs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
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
Import panProps.
Import finite_map alist.
Import extra.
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
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX.

Import Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy Qjh Qzu QNw QkU Qayc QQy QO2 QOi QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp.
Local Opaque Yi guestAst evaluate.
 

Import Qxw Qb4C.

 
Definition Yrl {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=
exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbE/\
YOl x tx floor log kbuf address prior(w2n rn) /\
Yss x log(w2n rn)(Yv6 x tx address prior) /\
Yam x bs pl rows n bo arr tx log builder msg fence first/\YtQ x tx log/\
Yue x bs pl rows n bo arr tx log builder msg fence first L/\
(forall p,Yf1 prior p ->exists q,List.In q L/\Yx q=p).

Lemma YTF {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
Yrl x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn&L&R);exists rn,prior,L;exact R. Qed.

Lemma YetI {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,Yrl x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn&prior&L&R);exists prior,rn,L;exact R. Qed.

 
Definition YjT {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,Yrl x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\YQP lo prior.

Lemma YetJ {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
YjT x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior&R&_);exact(YTF x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.

Lemma YIL {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
Yl y=Yl x ->Yrl x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
Yrl y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn&L&N&Cap&D&T&R&O&E&Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YeMk x y _ _ _ _ _ _ _ Fr D).
- change(Yss(Yl y)log(w2n rn)(Yv6(Yl y)tx address prior));rewrite Fr;exact T.
- exact(YeZC x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(YeZV x y _ _ Fr O).
- exact(YeZW x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.

Theorem YetK {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
Yrl x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yrl y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn&L&N&Cap&D&T&R&O&E&Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Yc0 x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(Yea3 x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry&Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(Yea4 x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Yc0 x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeLK x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;apply Keep;unfold YB in Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- lia.
-- pose proof(YiI x hp outer b n0 Tro Seg);lia.
-- pose proof(YiI x hp r b n0(proj1(Rws r Ir))Seg);lia.
+intros i I C0 C16.
rewrite(YeaA x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(YeaA x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(YeaA x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+exact(YeaB x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(YeaB x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(YeaA x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeaA x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeaA x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yj in*;rewrite Keep;[exact Gc|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.

Lemma YY4 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
Yl y=Yl x ->YjT x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YjT y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior&R&Fl);exists prior;exact(conj(YIL x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End Qxs.

Module QEz.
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
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:= (fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.




End RollbackDispatch.
End QEz.

Module Qb4D.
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
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB.
Import asm.
Import panLang.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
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
Import panProps.
Import finite_map alist.
Import extra.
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

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QrX QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz QN Qa8 Qby QaC QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX.

Import Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 Qjh Qzu QNw QkU QPm QNN QO7 QQr QSD Qayd QHy QED QDy QCF QtN Qd1 Qayc QQy QO2 QOi QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qxw Qxs QEz Q7x Qb4C.

Theorem YetL {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
YjT x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YjT y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&R&Fl)Hf Kj Kl Kc Bf Af;exists prior;
exact(conj(YetK x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.

Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P:= (fun x:state 64 F=>YjT x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YetM(s t:state 64 F)stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YetL s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem YetN(s t:state 64 F)(op:word 64)ev rec:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->P z/\Ya3 z ev rec) ->
evaluate(YA,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&_).
exact(YY4 z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Ez&Cz&Bz&Sz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
apply(YY4 u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(YetM entry u Ymy _(YY4 z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ymy,entry)(proj1 Mz)_ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End FlooredDispatch.

Theorem YetO {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbE ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YOl e tx floor log kbuf address prior(w2n rn) ->
Yss e log(w2n rn)(Yv6 e tx address prior) ->
YS bs pl rows n bo arr tx log builder fence first log YJ ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yam e bs pl rows n bo arr tx log builder msg fence first ->YtQ e tx log ->
Yue e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,Yf1 prior p ->exists q,List.In q L/\Yx q=p) ->
witer QkU.journal_guard journal_body e w ->
Yrl w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(YedT e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(Yea0 e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,(List.filter(fun r=>bool_decide(Yau r=32))rws).
assert(Cc:w2n count<=YbE)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(YxY log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yj w(YgQ log i)off=Yj e(YgQ log i)off).
{ intros off O;unfold Yj;apply Keep;right;unfold YB;rewrite Yq by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yj in*;rewrite Keep;[exact Gc|left;unfold YB;rewrite Yq by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.

 
Theorem YetP {F}(mid ep:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
mapped mid ->YjT mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YS bs pl rows n bo arr tx log builder fence first log YJ ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
evaluate(epilogue_call,mid)=(None,ep) ->YjT ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(Y9k mid ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- exact(YY4 mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(YY4 w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior&Rm&Fl);exists prior;split;[|exact Fl].
destruct(YIL mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YetO e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Qb4D.

Module Qb4E.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw7 QfZ Qas Qa5 Qaq Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Import Q2c QVD QaI Qaw8 Qb2 QAy Qbj Qfi Qa5 Qio Qdj.
Lemma YetQ {F}(s t:state 64 F)hp top tab segments records zones r q:
YcM s hp tab segments records zones ->Yt2 segments records zones r ->
Ybe t top q ->Yx q=Yx r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
Yt2(Yv2 segments hp top)records zones q.
Proof.
intros Dir Sep(Base&W&Wide&Live)Addr Origin.
pose proof Dir as(P&Name&Floor&Bounds&I& [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->Yv2 segments hp top b n)by(intros b n S;unfold Yv2;destruct(decide _);[left|];exact S).
assert(Old:forall p n,YZ r p n ->YwH(Yv2 segments hp top)p n/\YeBt records zones p n).
{ intros p n R;destruct(Sep p n R)as((b&len&S&L&H) &A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(YcA _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
assert(Header:b=Yx q/\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
destruct Lay as((F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _(or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold Yv2;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+intros ad A;destruct(Rows ad A)as(b' &n&S&L&U);specialize(Bounds b' n S);left;lia.
+intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qb4E.

Module Qb4F.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw7 QfZ Qas Qa5 Qaq Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Import Q2c QVD QaI Qaw8 Qb2 QAy Qb4E Qb2t Qcp.
Theorem YetR {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall x,Ycy key(Yau dst)x ->exists b n,YmT owns rows b n/\YB b n x) ->
w2n key+Yau dst<=dimword 64 ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaP s hp dst ->YcY s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yt2 segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yv2 segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Yo4 hp segments records zones more records zones/\
YaP t top(YdA dst arrays) /\YcY t top owns(YdA dst arrays::rows) /\
(forall r,List.In r(YdA dst arrays::rows) ->Yt2 more records zones r) /\
(forall b len a,Yeo s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,YmT owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yeo s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcY s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YBW s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ync s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,Ycy key(Yau dst)x ->exists b n,YmT protected rows b n/\YB b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YeoI s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yv2 segments hp top).
assert(Shape:more=segments \/(more=Ypf segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yv2;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ypj s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YetQ s t hp top directory segments records zones dst(YdA dst arrays)Dir
(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4F.

Module Qb4G.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas QaI QlS Qa5 Qato QhZ Qcj Qbj Qb2 QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO.
Open Scope N_scope.
Import QFp Qcp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Ql2 Qb2t.
Import finite_map.
Import panLang.
Import Qaw7 QfZ Qas Qa5 Qaq Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa Q2c QVD QaI Qaw8 Qb2 QAy Qb4E Qb2t Qcp Qb4F.

 
Theorem YetS {F}(s t:state 64 F)hp owns r rows key value ret:
YaP s hp r ->YcY s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
YoP(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcZ(table_arrays_at r))(table_stride r)key(Yau r) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdA r new=r \/w2n hp<=w2n(array_keys new)) /\YaP t stop(YdA r new) /\YcY t stop owns(YdA r new::rows) /\
forall b n a,YmT owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yav(YmT owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YmT owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcA _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,YmT owns rows b n ->YB b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Ykj s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End
(proj1(Yfg _ _)Full b n O)C). }
destruct(YoS s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (YdA r a=r \/w2n hp<=w2n(array_keys a)) /\
YaP t stop(YdA r a) /\Yav(YmT owns rows)(YdA r a)).
{ destruct(YeKh s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(YqI _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeZA t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=YdA r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yly s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YDt;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.

Local Abbreviation body:=(Yh guestFn_htab_set).
 
Theorem YetT {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YoP(Yx dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(YcZ(table_arrays_at dst))(table_stride dst)key(Yau dst) ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaP s hp dst ->YcY s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yt2 segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yv2 segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdA dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YcM t top directory more records zones/\Yo4 hp segments records zones more records zones/\
YaP t top(YdA dst arrays) /\YcY t top owns(YdA dst arrays::rows) /\
(forall r,List.In r(YdA dst arrays::rows) ->Yt2 more records zones r) /\
(forall b len a,Yeo s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,YmT owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yeo s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcY s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YBW s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ync s hp directory segments records zones Dir b len Piece)]. }
destruct(YetS s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yv2 segments hp top).
assert(Shape:more=segments \/(more=Ypf segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yv2;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ypj s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YetQ s t hp top directory segments records zones dst(YdA dst arrays)Dir
(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4G.

Module Qb4H.
Import Qa3 Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QfZ Qas Qaq Qad QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaI Qb9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qcp QHU Qb4G QkU QaC Qth QB1 QoX Qkk QlP Qac QlS.
 
Definition YetU {F}(x:state 64 F)log b len(extra:word 64->Prop):=
exists hp items count,Yo x hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals x)journal_key=Some(ValWord count) /\
YcY x hp(fun c k=>(c=b/\k=len) \/ (c=log/\k=YJ))items/\
List.NoDup(map Yx items) /\
(forall i tab,w2n i<w2n count ->Yj x(YgQ log i)0=Word tab ->List.In tab(map Yx items)) /\
(forall t,extra t ->List.In t(map Yx items)).
Definition YetV {F}(x:state 64 F)log b len:=YetU x log b len(fun _=>False).

Lemma YetW {F}(x y:state 64 F)hp owns items:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
YcY x hp owns items ->YcY y hp owns items.
Proof.
intros Mem Dom Byte(Rows&Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly x y hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.

Lemma YetX {F}(x y:state 64 F)log b len extra:
Yl y=Yl x ->YetU x log b len extra ->YetU y log b len extra.
Proof.
intros Same(h&items&count&P&A&L&N&Gr&ND&C&Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold Yo;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _(conj ND _)))))).
- exact(YetW x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold Yj;rewrite Mem;exact C|exact Covered].
Qed.

Lemma YetY {F}(s t:state 64 F)hp owns items tab key rv r:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YcY s hp owns items ->List.NoDup(map Yx items) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
List.In tab(map Yx items) ->Yx r=tab ->YaP s hp r ->YXs hp r key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->
exists stop items',Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz/\
YcY t stop owns items' /\map Yx items'=map Yx items/\
(forall b n a,owns b n ->YB b n a ->memory t a=memory s a) /\
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q&Eq&I).
assert(q=r)by(apply(Ya7 s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre&post& ->);rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
pose proof(YvG s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(Yd4v s t hp owns pre r post Gr ND D B Writes
(proj1(Yd5u s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G&W).
exists hp,(pre++r::post).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(YbG journal_key _(Ybx journal_key 10)(Yh guestFn_htab_del)
ltac:(vm_compute;reflexivity)s t _(proj1 M)Del).
- assert(Ne:forall q,List.In q(pre++post) ->Yx r<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx r)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YAR s hp owns _(r::pre++post)
(fun a=>proj2(middle_members pre post r a))Gr)as Group.
destruct(YetS s t hp owns r(pre++post)key v rv Row Group Ne Bounds(YeLP hp r key J)H Al Lim M T K V SetRun)
as(top&arrays&P&At&Span&Origin&Ready&Members&Keep).
exists top,(pre++YdA r arrays::post).
refine(conj P(conj At(conj(proj2 Span)(conj _(conj _(conj _ _)))))).
+exact(YAR t top owns _ _(fun a=>proj1(middle_members pre post(YdA r arrays)a))Members).
+rewrite !map_app;reflexivity.
+intros b n a O A;exact(Keep b n a(or_introl O)A).
+exact(YbG journal_key _(Ybx journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)s t _(proj1 M)SetRun).
Qed.

Import QZ.
Lemma YetZ {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:
YetU w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
88<=w2n log ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=YbE ->
w2n(count-n2w 1)%w<w2n count ->Yj w(YgQ log(count-n2w 1)%w)0=Word tab ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->Yo en hp ->Yx r=tab ->YaP en hp r ->YXs hp r key ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
YetU fin log b len extra/\forall a,YB b len a ->memory fin a=memory w a.
Proof.
intros(h&items&c&P&Al&Lim&N&Gr&ND&C&Covered)Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as<-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold Yo in E,H;rewrite H in E;injection E as<-.
assert(Ge:=YetW w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(YetY en fin hp _ items tab key rv r M H Al Lim Ge ND
ltac:(intros base bytes[[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]])
(C _ _ Lt Tab)Addr Row J T K Run)as(top&items' &Ptr&A&Max&G&Eq&W&Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _(conj G(conj _ _)))))).
+rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+now rewrite Eq.
+split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B&U).
unfold Yj in*;rewrite(W log YJ _(or_intror(conj eq_refl eq_refl)))in Slot.
*now rewrite Mem in Slot.
*unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.

Definition YIr {F}(x y:state 64 F)log:=
forall b len extra,88<=w2n b ->24<=len ->(forall hp,Yo x hp ->w2n b+len<=w2n hp) ->
YetU x log b len extra ->YetU y log b len extra/\forall a,YB b len a ->memory y a=memory x a.

Lemma pass_frame {F}(x y:state 64 F)log:Yl y=Yl x ->YIr x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(YetX x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.

Lemma Yeta {F}(x y z:state 64 F)log:Yl z=Yl y ->YIr x y log ->YIr x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr&W).
split;[exact(YetX y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qb4H.

Module Qb4I.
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
Import Qxw QNN Q7x QaC QkU Qe2 Qkf Qar QdB QEz QiV Qa3 Qbw Qdh Qep QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].

Import QCs.
Definition YRz(op:word 64):bool:=
match Ygc op dispatcher with
|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys
|_=>false
end.
Lemma YRC {F}(s t:state 64 F)op:
mapped s ->eval s Yaq=Some(ValWord op) ->YRz op=true ->
evaluate(YA,s)=(None,t) ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold YRz in Check;destruct(Ygc op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(Yk4 _ _ _ R(Ya0 s op)eq_refl)as(_&Same&_);rewrite Same in Exec.
exact(YbG key _(Ybx key 8)p(proj1(forallb_forall _ _)Check key In) (Ya0 s op)z r(proj1 M)Exec). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run).
- pose proof(YQ _(Ya0 s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run)).
exact(YbG key _(Ybx key 6)Ymy
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.

Lemma Yetb b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->YRz(n2w b)=true.
Proof.
intros[Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b[144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall(fun n=>YRz(n2w n))_)_ b In);vm_compute;reflexivity.
Qed.
End Qb4I.

Module Qb4J.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq QsC Qf0 QFT Qtv QatS QVJ QVQ QVX QW2 Qawc Qas Qcp Qmn Qte Q6G QIw QZD Qkk QlP QeP Quz Qfi Qio Qa5 Qbf Qej Qnq QHQ QgP Qjx QaH Qdj QdM QQ QSQ QvF QyP Qawa Q4i QatN Qasz QbQ QcC Qgb Qfj Qdz QpT Qlb QfK QBa QcN Qawb QarI Qb2 QJ Qaf QbO QG Qac QgV Qi9 QBI Q0Y QiH Qaw Qfu Qhw QWv QF2 QXl Q0I Qawf QPP Qoh Qib Qdo QaS QpK Q7Q Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QaQ Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb Qpv Q7C QaEd QaE5 QJC QBv Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc Qaxd Qab Qsk Q1d QeG QAy.
Import QbX Qbu ProtectedGlobal QdY Qaqg Qam QcI Qa2b QaE2 Q3f.
Import QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw QhV Qaxf QdL Qaxg Qaxh QWO QWl Q3p QaY0 Qd2 QaW QkH Qav Qbd Qhq QaY1 QaY2 QeR QaCE Qes QarS QMJ Qbt QbA Qyw QbR Qbs QkX QlS QfZ Qatp Qau8 Q65 Qdt Qacn Qaqi QNZ Qaqj Q57 Qars Qxb Qbl Qasq QzS Qau6 Qau7 Qasr Qarv QLb Qara Qarr Qaro QKg Qarw Qarb QuD QaYG QjI QZe QeS QnF Qim QbK Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ QdU Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY QaM Qcv Qcs QfM QfQ Qsh Qqh Qor QqD QMm QcY Qdx Ql3 Qq2 Qft Qeq Qfh Qe0 QdN QzJ QDm QEd QDC QmA QcG Qb0 Qhm QTv Qit QU5 Qiw QKJ Q8i QrC Qa0a Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qo9 Qa11 Qe5 Qa0W QfG QzH QaHk Qeb Qgj Qc6 Qqr QpF Qlt Qno Qve Qfk QiB Qcw QzI Qdn QeK Qek QcE Q7D Q8B QHj Q73 QkZ Q4K Q8C QaNj QjD Qb9 Qcj Qkj Qaan Qgo QfD Qg5 QgX Qby Qa9 Qbk Qf2 QfC QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx Qey QdS Qdm Qc8 Qfz QeL Qfq Qf6 Qf9 QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qca Qf3 QaC Qdc QhZ Qcl Qb1 Qgm QcF QiM Qkc Qdy Qf7 Qgg QcB Qj0 QgK QcW Qarq Qarp Q2b QiL Qaru Qarh Qarg Qarl Qarm Qaqe Qarn QaeI Qg1 QbI Qva QabT QRZ Q3h QUT QabZ Qabd Qaba QoK Qn4 QPF Qt6 QP3 QRI QHD Qa4 QsB QQB QaAr QaAz QaJS QaJb QMS QaJZ QaJc QaJd QaJe QaJg QaAx QaJf QaAu QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QaZP QaZQ QaZR QX4 QaJm QaJp QaZT QaZS QaZU Qaar Qaat Qaau QaZn QaZi QaZb QaZe Qaav QaJT Qaaw Qaax Qab0 Qgx Qcz Qky QaXF Qiq QSL QmY QDh QIU QaXx Qah4 QqU Qaxi Qaxj Qaxk Qaxm Qaxo QcL Qaxl Qaxp QaNI QAK Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QLN Q8x Qcx Qann Qcd QaXV Qbh Qm1 Q7I QaWv QuS QNQ Qaxr Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QnM Qaxz Qay0 Qay1 Qay2 Qay3 QFL Qar Qay4 Qay5 Qps Qtc QaX QaJ Qb4 Qbe Qay6 Qc1 QGN Qh5 QBV Qsd QAz Qwm Qdv Qas7 Qasb Qasm QfO QrW Qvp Qas0 Qasn Qaso Qasj QUr QW1 Qasp Qass Qau9 Qaty Qje QdV Qdf QnQ QA2 Qhv QqK QauA Qe9 QkI QYV QS1 Qatq Qkp QyQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yetc {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp(Ydi(Ybq bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) /\Yau r=60/\w2n arr+128<=w2n(Yx r) /\
YaB s hp r/\Yav(YL8 bs tx(old++fresh))r/\Yav(fun b len=>b=buf/\len=64)r/\
Yt2 segments records zones r.

Lemma Yetd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
Yl t=Yl s ->
Yetc s bs pl rows n bo arr tx log builder buf segments records zones ->
Yetc t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(Yetc(Yl t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qb4J.

Module Qb4K.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QGN Qatq Qcj Qass QbR.

Import Qh5 QkI QnQ QauC Qb4J Qkj.


 
Theorem Yete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav external item) ->
Yetc s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yetc t bs pl rows n bo arr tx log builder buf next records zones/\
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
destruct Ready as(L&_&Wide&Content);exact(Yha s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])xs ->
List.Forall2(YaR s tx)tx_rows ys ->YdP s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->Yav extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(YpQ s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YU in*;tauto. }
assert(Orig:YaZ s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaR s bs)(block_rows++[YaF])xs ->
List.Forall2(YaR s tx)tx_rows ys ->YdP s h owns(xs++ys) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\Yx q<>tab/\YZ q b len) /\YB b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b&len&R&W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(YeBp s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top&os&fs&P&Align&Hi&Bo&Tf&Full&Grow&Keep&_).
assert(SameName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))
by(exact(Yap _ _(proj1 storage_allocation_keeps_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:YaB t top r).
{ pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(YfF s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yo in P';rewrite P in P';injection P' as<-.
destruct(YpQ t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+exact ReadyAtExit.
+split;[|split;[exact Scratch|]].
*intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- destruct(proj2(proj1 Full q In)c k b len(or_intror(or_introl Seg))Sq);unfold YU;auto.
*intros b len Piece;destruct(SeparatedRanges b len Piece)as((p&size&Owned&L&U) &Away).
split;[exists p,size;auto|exact Away].
Qed.
End Qb4K.

Module Qb4L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import QarS Q65 ProtectedGlobal Qdd Qasj QMJ QaO.
Import QGN Qaty QbR QgG Qaz QkZ Qbc Q8e Qh5 Qac QauB Qb4J Qkj.


 
Theorem Yetf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YaZ s bs pl rows n bo arr tx log builder ->
Yetc s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
Yetc t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&Catalog).
pose proof(QgG.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Globals,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YB in Bound;lia.
- unfold YB in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YU,buf in*;unfold YB in Cell;lia. }
destruct(YeDM s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfF s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Yda s hp r b len Ready Seg);unfold YB in Cell;right;lia.
Qed.
End Qb4L.

Module Qb4M.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QGN Qcj QbR QkX Qh5 Qsd Qb4J Qkj QBV.

Example witness_preserves_storage_index:forallb(Qah.entry_ok(Yag true)Yqs)(functions guestAst)=true/\keeps_key(Yag true)Yqs after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Lemma Yetg {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
YaZ en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->
Yetc en bs pl rows n bo arr tx log builder buf segments records zones ->
Yetc last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaR last bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaR last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:YdP last next owns(old++fresh)).
{ apply(Yw6 en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Yda en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yo in P;rewrite H in P;injection P as<-.
destruct(YpQ last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfF en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Yda en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 QfK Qdz QcN Qdj QdM QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb Qb2 QdA QY Qec QaH Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p Qlb QcC QaY0 QaQ Qd2 QaW QbQ QkH Qav QlA Qbd QaB QaZ Qhq QaY1 QaY2 Qah QfV QeR QaCE Qes QarS QMJ Qbt Qbb Qas QbA Qa5 Qyw QaI QbR Qbs QkX Qfi QlS QfZ Qatp Qau8 Qc5 Qgv Qay QqY Qbc QbL Q6F QcK QfU Qa0 Q5d Qoe QdY QsC Qaqg Qak Qll Qsx Qf0 Qbo Q4i Qfd Qam Q65 Qdt Qbu Qacn Qaqi QNZ Qab Qaqj QeG Q57 Qars Qxb Qax Qbl Qasq Qao Qck QzS Qau6 QFJ Qau7 Qasr Qarv QLb Qara Qarr Qcp Qaro Quz QKg QaN Qarw Qarb Qoh QuD QaYG.
Import QjI QpK QeP QZe Qbj ProtectedGlobal QeS QnF Qim QbK Qgh.
Import QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip QeJ QdU Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD Qap QpE Qp9 QfI Qa1 QcX Qn3 Ql8 Qjm Qa6 Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY QaM Qcv Qcs QfM QfQ Qsh Qbv QbX Qqh Qor QqD Qa7 QMm QcY Qdx Ql3 Qq2 Qft Qeq Qfh Qe0 QdN Qdu QzJ QDm QEd QDC QmA QcG Qb0 Qhm QTv Qit QaE QjK QLF Qo0 QPL QUK QU1 QyP QSQ Qtv QFT QvF QRL QUq QT2 QR6 QVq Qsk QU5 Qiw QKJ Q8i QrC Qa0a Qa0L Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qo9 Qa11 Qe5 Qa0W QfG QzH QaHk QfF Qeu QaE1 QOI QaY QbE Qvy QaE2 Q3f QaE3 QWv QaER QgM QF2 Qqu Q8z QaES Qn8 QaCL QXl QaET QbD Qeb QBI Qgj Qc6 Qqr QpF Qlt QvH Qno Qve Qfk QiB Qcw QzI Qdn QeK Qek QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaNj QjD Qb9 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).

 
Import Qkj.
Definition Yeth {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp ix,Yo s hp/\aligned 3 hp/\w2n h0<=w2n hp<=w2n Yz/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\Yau ix=60/\YaB s hp ix/\Yav(Yum owns buf)ix/\Yx ix=Yx ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma Yeti {F} ref h0 buf owns(s t:state 64 F):
Yl t=Yl s ->Yeth ref h0 buf owns s ->Yeth ref h0 buf owns t.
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
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Context(ref:table_instance).
Lemma Yetj:forall s t rv,reached root start(YhF true)s ->Ya s(strlit "kb")buf ->
Yeth ref h0 buf owns s ->evaluate(YhF true,s)=(Some(panSem.Return rv),t) ->
Yeth ref h0 buf owns t/\Yb8 owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(Yn _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp&r&H&A& (Lo&Max) &Name&Width&Ready&Apart&Addr&Prior).
destruct(YeDZ true s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye2S true s en C Site)as(tab&key&val&Table&T&Kk&V).
rewrite(proj2(Yak _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as<-.
pose proof(YeDd true s en buf C K Site)as Arg.
destruct(Yo9 YbjI(YhF true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YeO4 initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaB en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfF s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbD _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(Yha s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(Ye9x true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site a);unfold YB in Cell;unfold YU in Ap2;lia. }
assert(Bounds:forall b len,Yum owns buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YeDe en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl ltac:(pose proof(w2n_lt h0);lia)T Arg V SetRun)
as(top&arrays&Hp&Ag&Span&New&Away2&Rel&Words).
assert(Glob:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true)).
{ exact(Yap _ _(proj1 storage_allocation_keeps_index)(YhF true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(YdA r arrays);split;[change(Yo(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(YaB(Yl t)top(YdA r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(Ye9x true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site x);unfold YB in Cell;unfold YU in Ap2;lia.
Qed.

End Alloc.
End Qb4N.

Module Qb4O.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 QfK Qdz QcN Qdj QdM QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb Qb2 QdA QY Qec QaH Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p Qlb QcC QaY0 QaQ Qd2 QaW QbQ QkH Qav QlA Qbd QaB QaZ Qhq QaY1 QaY2 Qah QfV QeR QaCE Qes QarS QMJ Qbt Qbb Qas QbA Qa5 Qyw QaI QbR Qbs QkX Qfi QlS QfZ Qatp Qau8 Qc5 Qgv Qay QqY Qbc QbL Q6F QcK QfU Qa0 Q5d Qoe QdY QsC Qaqg Qak Qll Qsx Qf0 Qbo Q4i Qfd Qam Q65 Qdt Qbu Qacn Qaqi QNZ Qab Qaqj QeG Q57 Qars Qxb Qax Qbl Qasq Qao Qck QzS Qau6 QFJ Qau7 Qasr Qarv QLb Qara Qarr Qcp Qaro Quz QKg QaN Qarw Qarb Qoh QuD QaYG.
Import QjI QpK QeP QZe Qbj ProtectedGlobal QeS QnF Qim QbK Qgh.
Import QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip QeJ QdU Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD Qap QpE Qp9 QfI Qa1 QcX Qn3 Ql8 Qjm Qa6 Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY QaM Qcv Qcs QfM QfQ Qsh Qbv QbX Qqh Qor QqD Qa7 QMm QcY Qdx Ql3 Qq2 Qft Qeq Qfh Qe0 QdN Qdu QzJ QDm QEd QDC QmA QcG Qb0 Qhm QTv Qit QaE QjK QLF Qo0 QPL QUK QU1 QyP QSQ Qtv QFT QvF QRL QUq QT2 QR6 QVq Qsk QU5 Qiw QKJ Q8i QrC Qa0a Qa0L Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qo9 Qa11 Qe5 Qa0W QfG QzH QaHk QfF Qeu QaE1 QOI QaY QbE Qvy QaE2 Q3f QaE3 QWv QaER QgM QF2 Qqu Q8z QaES Qn8 QaCL QXl QaET QbD Qeb QBI Qgj Qc6 Qqr QpF Qlt QvH Qno Qve Qfk QiB Qcw QzI Qdn QeK Qek QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaNj QjD Qb9 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qkj Qb4N Qbj Qa5 Qdj Qad.

 
Definition Yetk(ai si:table_instance):=Yav(YZ ai)si/\Yav(YZ si)ai.




Lemma Yetl {F}(s:state 64 F)hp r:YaB s hp r ->forall c k,YZ r c k ->w2n c+k<=w2n hp.
Proof. intros(B&_&Wide&C)c k S;destruct(Yha s hp _ _ _ _ C B Wide c k S)as(_&_&Hi);exact Hi. Qed.

 
Lemma Yetm {F}(s:state 64 F)hp r:
YaB s hp r ->forall c k,YZ r c k ->
(c=Yx r/\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_&_&_&C);destruct C as(_&_&_&_&_&Shape).
assert(Lay:exists pos cap',YdE s(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(Yau r)(table_stride r)cap' /\cap'=YcZ(table_arrays_at r)).
{ destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos&cap' & ((Hd&NE&OE) &K88&KN&_) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.

 



Import QcC QdM QBa QfK QaH.

Lemma Yetn {F}(s:state 64 F)tab off v v':Yan s tab off v ->Yan s tab off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma Yeto(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.

 
Lemma Yetp {F}(s:state 64 F)stop tab size stride segs hp r:
Yzt s stop tab size stride segs ->YaB s hp r ->Yx r=tab ->
forall c k,YZ r c k ->w2n tab<=w2n c/\w2n c+k<=w2n stop.
Proof.
intros(ks&ns&ord&half&L&Hd&_&_&_&_&_&End&_)(B&W&Wide&C)Addr.
destruct C as(_&_&_&_&EndR&Shape).
assert(LH:exists pos next,YdE s(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(Yau r)(table_stride r)(YcZ(table_arrays_at r)) /\
Ydf s(Yx r)(n2w 0)next(YcZ(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay&Hr&_)|(pos&next& ((Lay&Hr) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos&next&Lr&Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88&NO&OL) &K88&KN&_&_&_&S8&S32&S40&_&S48).
pose proof Lr as((H88' &NO' &OL') &K88' &KN' &_&_&_&S8' &S32' &S40' &_&S48').
pose proof(Yetn s tab 32 _ _ S32 S32')as Ek.
pose proof(Yetn s tab 40 _ _ S40 S40')as En.
pose proof(Yetn s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_&C80).
destruct(Hr 80(n2w(YcZ(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_&C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt Yz);pose proof(w2n_lt stop).
assert(Ec:2*half=YcZ(table_arrays_at r)).
{ change((2*half)mod dimword 64=YcZ(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(Yetn s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply Yeto;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.

Import QeR QbR.
Example Yetq:Yag false=strlit "bal_idx_accts" /\Yag true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem Yetr {F}(s:state 64 F)lo buf ai si ha hs:
initialized_builder_tables s lo buf YvL ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) ->YaB s ha ai ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) ->YaB s hs si ->
Yetk ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct Yetq as(Na&Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables YvL builder_name builder_size builder_stride]in Init.
destruct Init as(stop1&_&_&_&stop2&G2&_&E2&stop3&G3&_&E3&_).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(Yetp s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(Yetp s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_&HiA);destruct(SpS c k Sc)as(LoS&_);unfold YU;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS&_);destruct(SpA c k Sc)as(_&HiA);unfold YU;lia.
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
Import Qar QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import Parameters.
Import QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qah Qdy QfQ Qao Qcv Qcq Qcs Qav QG QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag Qaso Qxb QbR QLb Qasj QUr Qyw QaI Qars Qaqi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QkX QW1 QlC QcU Qasp Qasr Qbj QlS Qbh Qbi Qaq Qah Qass Qau6 Qau7 Qau8 Qes QiY QMm Qih Qau9 QGN Qaty Qje QdV Qdf QnQ QA2 Qhv QqK QauA Qe9 QkI QYV QS1 Qh5 Qb4J Qkj Qb4O Qaxj Qb9 Qcj QeR QbR.

 
Definition builder_indices_apart {F}(s:state 64 F):=
forall ai si ha hs,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) ->YaB s ha ai ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) ->YaB s hs si ->Yetk ai si.

Lemma Yets {F}(s:state 64 F)lo buf:
initialized_builder_tables s lo buf YvL ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(Yetr s lo buf ai si ha hs Init). Qed.






 



 



 
End Qb4P.

Module Qb4Q.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QGN Qatq Qcj Qass QbR.

Import Qh5 QkI QnQ.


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
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import QarS Q65 ProtectedGlobal Qdd Qasj QMJ QaO.
Import QGN Qaty QbR Qh5 Qac.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Import alignment.
Import QgK Qdc.
Import QarS Q65 ProtectedGlobal Qdd Qasj QMJ QaO.
Import QGN Qaty QbR QgG Qaz QkZ Qbc Q8e Qh5 Qac.

Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgG Qaz.
Import alignment.
Import Qkp Qdf Qhv QkI Qe9 Qcj Qau4 Qh5 QWG QauC.


Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QGN QbR QkX.



Import Qb4J Qkj Qh5 QauB QauC QauD Qsd Qb4K Qb4L Qb4M QBV.

Import Qb4P Qb4O Qaxj Qb9 Qcj QbA QWG Q65 Qbc.

 
Definition Yett {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=
YqD s bs pl rows n bo arr tx log builder buf segments records zones/\
Yetc s bs pl rows n bo arr tx log builder buf segments records zones/\
builder_indices_apart s.

 
Lemma Yetu {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
YaZ s bs pl rows n bo arr tx log builder ->
Yett s bs pl rows n bo arr tx log builder buf segments records zones ->
exists hp ai si,Yo s hp/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) /\YaB s hp ai/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) /\YaB s hp si/\
(forall b len,YZ ai b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\
(forall b len,YZ si b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\
Yav(fun b len=>b=buf/\len=64)ai/\Yav(fun b len=>b=buf/\len=64)si/\
w2n arr+128<=w2n(Yx ai) /\w2n arr+128<=w2n(Yx si).
Proof.
intros(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds)(Ia&Is&_).
destruct(Ia hp old fresh H B T Gr)as(ai&Na&Wa&Oa&Ra&Pa&Ka&_).
destruct(Is hp old fresh H B T Gr)as(si&Ns&Ws&Os&Rs&Ps&Ks&_).
assert(Span:forall r,YaB s hp r ->Yav(YL8 bs tx(old++fresh))r ->
forall b len,YZ r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(Yda s hp r b len R Seg)as(L&E).
pose proof R as(Lo&_).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold YU in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.

 
Lemma Yetv {F}(s t:state 64 F)ai si ha hs ha' hs':
builder_indices_apart s ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ai)) ->YaB s ha ai ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx si)) ->YaB s hs si ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
YaB t ha' ai ->YaB t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:Yx ai'=Yx ai)by congruence.
assert(Es:Yx si'=Yx si)by congruence.
rewrite(Ya7 t ha2 ha' ai' ai(YaQ _ _ _ Ra2)(YaQ _ _ _ Ra')Ea).
rewrite(Ya7 t hs2 hs' si' si(YaQ _ _ _ Rs2)(YaQ _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

Lemma Yetw {F}(s t:state 64 F):Yl t=Yl s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx ai)))in Ga.
change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx si)))in Gs.
change(YaB(Yl t)ha ai)in Ra;change(YaB(Yl t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

 
Lemma Yetx {F}(s t:state 64 F)hp r:
YaB s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->YaB t hp r.
Proof. intros R D B K;exact(YeOA s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma Yety {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
Yl t=Yl s ->
Yett s bs pl rows n bo arr tx log builder buf segments records zones ->
Yett t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia&Is&Ap);split;[exact(YeDl s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(Yetd s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(Yetw s t E Ap)].
Qed.
Theorem Yetz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YaZ s bs pl rows n bo arr tx log builder ->
Yett s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
Yett t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia&Is&Ap)Globals D Byte Around.
split;[exact(YeDk s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(Yetf s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(Yetu s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))
as(hp&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_&_&Oa&Os).
assert(K:forall r,w2n arr+128<=w2n(Yx r) ->YaB s hp r ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(Yda s hp r b len R Seg);unfold YB in Cell;right;unfold buf0 in*;lia. }
exact(Yetv s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals)ltac:(now rewrite Globals)
(Yetx s t hp ai Ra D Byte(K ai Oa Ra))(Yetx s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma Yeu0 {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
YaZ en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->
FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->
Yett en bs pl rows n bo arr tx log builder buf segments records zones ->
Yett last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia&Is&Ap).
split;[exact(YeF5 en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(Yetg en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(Yetu en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))
as(h&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_).
unfold Yo in H,H0;rewrite H0 in H;injection H as<-.
assert(K:forall r,(forall b len,YZ r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) ->
forall b len a,YZ r b len ->YB b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold YB in Cell;lia. }
exact(Yetv en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks
(Yetx en last hp ai Ra D B(K ai Sa))(Yetx en last hp si Rs D B(K si Ss))).
Qed.


Theorem Yeu1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav external item) ->
Yett s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yett t bs pl rows n bo arr tx log builder buf next records zones/\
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
destruct(YeDn s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)
as(A& (h1&t1&ai&H1&T1&Ga&Ka&Ra&Ra')).
destruct(Yete s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)
as(S& (h2&t2&si&H2&T2&Gs&Ks&Rs&Rs')).
split;[split;[exact A|split;[exact S|exact(Yetv s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem Yeu2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav external item) ->
Yett s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yett t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@Yeu1 F);try eassumption.
Qed.
Theorem Yeu3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
Yett s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yett t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(Yeu2 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W].
Qed.
End Qb4Q.

Module Qb4R.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qj5 QdV Qdf Qas Qaq Qa5 QbR Qb9 Qcj.

Open Scope N_scope.

Import QmQ.

 
Definition Yeu4 {F}(s:state 64 F)hp directory segments records zones ceiling:=
Y4J s hp directory segments records zones ceiling/\
(forall item,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx item)) ->
YaB s hp item ->forall b len,YZ item b len ->w2n b+len<=ceiling).

Lemma Yeu5 {F}(s:state 64 F)hp directory segments records zones ceiling:
YcM s hp directory segments records zones ->w2n hp<=ceiling ->
Yeu4 s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(YeFV s hp directory segments records zones ceiling Dir Bound)|].
intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(Yha _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.

Lemma Yeu6 {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:
YcM s hp directory segments records zones ->
Yeu4 s hp directory segments records zones ceiling ->
(forall b len,Yeo s hp directory segments records zones b len ->
forall a,YB b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
YaB s hp index ->YaB t top index ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx sindex)) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
YaB s hp sindex ->YaB t top sindex ->
Yeu4 t top directory more records zones ceiling.
Proof.
intros Dir(Reads&SReads)Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(YeFW s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:Yx item=Yx sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(Ya7 t top top item sindex
(YaQ t top item Ready)(YaQ t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qb4R.

Module Qb4S.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgG Qaz.
Import alignment.
Import Qkp Qdf Qhv QkI Qe9 Qcj Qau4 Qh5 QWG QauC QauD Qb4J Qb4Q Qb4R.

 

Theorem Yeu7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
Yett s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
Yett t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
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
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Yett en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(Yety s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(Yety fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(Yeu3 en fin bs pl rows n bo arr tx log builder false row(Yx item)addr(n2w 1)rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
End Qb4S.

Module Qb4T.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QGN Qcj QbR QkX Qh5 QBV Qb4M Qsd Qb4J Qb4Q Qb4R Qb4S.

 

Theorem Yeu8 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log builder ->Yett en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yett last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y19 en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
apply(Yeu0 en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold YwA;cbn[List.map List.In];tauto.
- apply Gl;unfold YwA;cbn[List.map List.In];tauto.
- exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- exact(Yap _ _(proj1 witness_preserves_storage_index)(after_block_read,en)C(proj2 witness_preserves_storage_index)_ _ Run).
Qed.
End Qb4T.

Module Qb4U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qb2 Qgm QiM Qeb QDi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QJc Qsm Qno QMJ.
Import SourceSemantics.
Import QXT QnR QUr QX5 QiL Qcw Qf7 Qgg Qai Qan QcB Qaj QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYp QX6 Qxb QLb Qcw QW1 QS0 QVP QVI QWd Qjb Qh8 QeG QdT QbO Qco Qjw QDi Qai Qah Qvp Qag Qa9 QTs QEt QhV QI5 Q0u QGN Qar QUc Qeu Q0g QBU QzS QZY QLL Q0h.
Import alignment.

Import Qu3 QZC Q0v QS1 Q0w QN1 Qb9 Qcj QWG Qaz Qkp Qdf Qe9 Qhv Qem Qd7 Qh5 Qac.

Import Qez Qb4J Qb4Q Qb4R Qb4S Qb4T.

 

Definition YT0 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcM s hp directory segments records zones/\
Ylr s hp bs pl rows n bo arr tx log builder segments records zones/\
Yett s bs pl rows n bo arr tx log builder buf segments records zones/\
Yv1 directory records zones floor/\floor<=w2n hp/\
YRd segments records zones bs tx buf cell.

Lemma Yeu9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yl t=Yl s ->YT0 s bs pl rows n bo arr tx log buf cell directory floor ->
YT0 t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(Yt1 s t hp directory segments records zones Frame Dir).
- split.
+change(Ylr(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(Yety s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qb4U.
