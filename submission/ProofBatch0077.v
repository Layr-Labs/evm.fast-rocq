From Candidate Require Import ProofBatch0076 ProofBatch0074 ProofBatch0057 ProofBatch0000 ProofBatch0013 ProofBatch0002 ProofBatch0024 ProofBatch0012 ProofBatch0007 ProofBatch0070 ProofBatch0020 ProofBatch0047 ProofBatch0053 ProofBatch0068 ProofBatch0039 ProofBatch0054 ProofBatch0003 ProofBatch0055 ProofBatch0001 ProofBatch0046 ProofBatch0040 ProofBatch0044 ProofBatch0051 ProofBatch0011 ProofBatch0006 ProofBatch0028 ProofBatch0071 ProofBatch0067 ProofBatch0072 ProofBatch0069 ProofBatch0034 ProofBatch0063 ProofBatch0043 ProofBatch0045 ProofBatch0014 ProofBatch0023 ProofBatch0029 ProofBatch0018 ProofBatch0021 ProofBatch0022 ProofBatch0061 ProofBatch0065 ProofBatch0056 ProofBatch0059 ProofBatch0032 ProofBatch0075 ProofBatch0036 ProofBatch0009 ProofBatch0042 ProofBatch0035 ProofBatch0026 ProofBatch0025 ProofBatch0010 ProofBatch0004 ProofBatch0005 ProofBatch0052 ProofBatch0049 ProofBatch0038 ProofBatch0037 ProofBatch0050 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0041 ProofBatch0058 ProofBatch0062 ProofBatch0019 ProofBatch0073 ProofBatch0064 ProofBatch0066 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Stdlib Require ZArith.
Module Qb3T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaK Qbi Qhx QsM Qat Qau Qa0 QbO Qcy QZ Qa8 Qaa QaT QU QbC QaP.
Import lemmas.
Import Qbi QsM Qbl.
Import Qaxz.
Import pan_commonProps.
Theorem Yemr {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret peer j kept prior:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->List.nth_error tx_rows j=Some peer ->(if in_block then True else row<>peer) ->Yl s(if in_block then bs else tx)(record_offset row)=Word dst ->Yl s tx(record_offset peer)=Word(Yq kept) ->Ybi s prior kept ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall b len a,YV kept b len ->YC b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Index Different Slot Field Kept M T K V Run.
destruct(Ybq s tx _ fresh peer Tx(List.nth_error_In _ _ Index))as(xs&q&ys&Eq& (_&Sl) &_&Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(Ya9 s hp prior q kept(proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\Yq target=dst/\table_stride target=record_stride row).
{ destruct in_block.
- destruct(Ybq s bs _ old row Block Member)as(pre&target&post&Eq0& (_&Cell) &_&Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq0;apply in_elt|auto].
- destruct(Ybq s tx _ fresh row Tx Member)as(pre&target&post&Eq0& (_&Cell) &_&Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq0;apply in_elt|auto]. }
assert(Distinct:dst<>Yq q).
{ rewrite map_app in ND;apply NoDup_app_remove_r in ND.
destruct in_block.
- destruct(Ybq s bs _ old row Block Member)as(pre&target&post&Old& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as ->;rewrite Old,<-app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq target)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;rewrite Eq;apply in_elt.
- destruct(List.In_nth_error _ _ Member)as(i&I).
destruct(YES _ _ _ i row Tx I)as(u&U& (_&Su) &_).
destruct(YES _ _ _ j peer Tx Index)as(v&Vv& (_&Sv) &_).
rewrite Slot in Su;rewrite Field in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in ND;apply NoDup_app_remove_l in ND;intro Same.
assert(E:i=j).
{ apply(proj1(List.NoDup_nth_error _)ND i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,Vv;cbn;congruence. }
subst i;rewrite Index in I;injection I as<-;apply Different;reflexivity. }
destruct Selected as(target&It& <- &Size).
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.
intros b len a Seg Cell.
destruct Rq as(Base&Width&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L&Len&Hi).
exact(Yla s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi(proj1(YfK _ _)(proj2 Gr target q It Iq Distinct)_ _ Seg)Cell).
Qed.
Import Q0i QcA.
Theorem Yems {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else row<>Ywz) ->Yl s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YRr s tx fence ->Yl t tx 16=Yl s tx 16 ->YRr t tx fence.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YWU s t tx fence Seed D B Field);intros item Cell Ready.
exact(Yemr s t bs tx msg fence first owns in_block row dst key value ret Ywz 1%nat item fence R Member eq_refl Diff Slot Cell(YaQ s fence item Ready)M T K V Run).
Qed.
Theorem Yemt {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->YRr s tx fence ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->YRr t tx fence.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own Seed D B Keep.
apply(YWU s t tx fence Seed D B).
- unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywz tx_rows)by(unfold Ywz,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya9 s h fence q r Rq(YaQ s fence r Ready)).
change(Yl s tx 16=Word(Yq q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydo s fence r b len Ready Seg)as(L&H).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
End Qb3T.
Module QFk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ Qab QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas Qhx Qau QbO Qae QZ Qa8 Qaa QaT QaP.
Import lemmas.
Import Qww.
Import pan_commonProps.
Import Q0i Qb3T QHq Qdl Qbs.
Definition Yv7 {F}(s:state 64 F)tx fence:=storage_before s tx fence/\YRr s tx fence.
Lemma Yemu {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yv7 s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->Yv7 t tx fence.
Proof.
intros R Own(S&A)D B G Keep;split.
- pose proof R as(h&os&fs&ws&_&_&_&H&_).
apply(YEq s t tx fence S D G);intros;apply Keep;lia.
- exact(Yemt s t bs tx msg fence first owns R Own A D B Keep).
Qed.
Lemma Yemv {F}(site route:state 64 F)ls tx msg bs fence first packet stop owns:storage_before site tx fence ->Yeia site bs tx fence ->YaW site bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yv7 route tx fence.
Proof.
intros S Cold Own Prefix Frame Room;pose proof Own as(h&os&fs&ws&_&_&_&_&_&MF&_).
destruct Frame as[H T A Span BG TG Dom Byte Keep].
refine(Yemu site route bs tx msg fence first owns(YAr site bs tx msg fence first owns Own)Prefix(conj S(Yemp site bs tx fence Cold))Dom Byte TG _).
intros a L Bound;apply Keep;lia.
Qed.
Lemma Yemw {F}(s t:state 64 F)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->Yv7 s tx fence ->table_heap_frame s t h top ->Yv7 t tx fence.
Proof.
intros(h0&os&fs&ws&Ptr&_&_&_&TxFit&MF&FF&FH&_) (Storage&Account) [H T A Span BG TG Dom Byte Keep].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- apply(YEq s t tx fence Storage Dom TG);intros;apply Keep;lia.
- apply(YWU s t tx fence Account Dom Byte).
+unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
+intros row Field Ready b len a Seg[Lo Hi];apply Keep;destruct(Ydo s fence row b len Ready Seg);lia.
Qed.
End QFk.
Module QXy.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau QeN Qat Qfw QaT Qa8 QT QJ QZ QaP Qel Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit Qab QJ Qat.
Open Scope N_scope.
Import Qa8 Qln QBR QVS Qatg Qx9 Qgl QdN QCh Qhl.
Lemma Yemx {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len: (forall p n,YVl s hp tab size stride parts p n ->w2n p+n<=w2n b) ->Yov s hp tab size stride parts(fun _ p=>records p) ->Yov s hp tab size stride(YeYk parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Ywl parts tab stride ks ns ord cap ->Ywl(YeYk parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(High:w2n ord+(cap+1)*8<=w2n b).
{ apply Ceiling;exists ks,ns,ord,pos,cap;split;[exact Layout|split;[exact End|split;[exact Min|split;[exact Installed|split;[exact Apart|right;right;right;auto]]]]]. }
destruct Layout as((Lo&Nodes&Order) &Keys&Rel&_);unfold YoM;repeat split;right;lia. }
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
Theorem Yemy {F}(s:state 64 F)hp tab parts records zones fence bytes:YcW s hp tab parts records zones -> (forall p n,YeK s hp tab parts records zones p n ->w2n p+n<=w2n fence) -> (forall ad k p n,records ad ->zones ad k p n ->w2n p+n<=w2n fence) ->88<=w2n fence ->24<=bytes ->w2n fence+bytes<=w2n hp ->let more:=YeYk parts fence bytes in YcW s hp tab more records zones/\YcL more records zones fence bytes.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)Reads Zones Lo Wide End more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(Yemx s hp tab 20 24 parts records fence bytes(fun p n P=>Reads p n(or_introl P))Index)|].
refine(Ye8j s s hp hp parts more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists fence,bytes;split;[right;auto|lia]|split].
+intros ad I;left;exact(Reads ad 40(or_intror(or_introl(conj I eq_refl)))).
+intros ad k p n I Z;left;exact(Zones ad k p n I Z).
Qed.
End QXy.
Module QIN.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau Qbh QeN Qat Qfw Qae QaK QaC QaT Qa8 QT QJ QZ QaP Qbi QaQ Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT Qit Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qa8 QaQ Qln QBR Qbu QwM QeN Qbh.
Lemma Yemz parts records zones p n q size:YcL parts records zones p n ->w2n p<=w2n q ->w2n q+size<=w2n p+n ->YcL parts records zones q size.
Proof.
intros((b&cap&Known&Lower&Upper) &Recs&Lists)L U.
split;[exists b,cap;split;[exact Known|lia]|split].
- intros ad I;destruct(Recs ad I);unfold YU in*;lia.
- intros ad k base len I R;destruct(Lists ad k base len I R);unfold YU in*;lia.
Qed.
Lemma YnV {F}(s:state 64 F)hp r b n:Ybi s hp r ->YV r b n ->w2n(Yq r)<=w2n b.
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_).
destruct Layout as((Lo&Nodes&Ord) &Keys&Rel&_);intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma YCi {F}(s:state 64 F)msg warm:List.Forall2(YaV s msg)message_access_rows warm ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->forall r,List.In r warm ->w2n msg+176<=w2n(Yq r).
Proof.
intros W A B;inversion W as[|a r aa rs R Tail];subst.
inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yl s msg 152=Word(Yq r))in R;change(Yl s msg 160=Word(Yq q))in Q.
unfold Y8 in A,B;unfold Yl in R,Q;rewrite R in A,B;rewrite Q in B;cbn in A,B.
intros x[<-|[<-|[]]];lia.
Qed.
Theorem Yen0 {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:Y7 s bs tx msg fence first owns ->Yn s hp ->YcL parts records zones fence(w2n hp-w2n fence) ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->YBY s hp parts records zones msg.
Proof.
intros(h&os&fs&ws&H&Al&High&Bs&Tx&Low&M&End&Bg&Tg&Rows&Tr&Warm&Gr&_)Ptr Slab A B.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
split;[apply(Yemz _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(Yemz _ _ _ _ _ _ _ Slab).
- pose proof(YCi s msg ws Warm A B r I);pose proof(YnV s hp r p n Ready Seg);lia.
- destruct Ready as(Base&Width&Wide&Live);pose proof(YcI s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
End QIN.
Module Qg8.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qau Qbu QBT QaQ QIN Qb2 Qbh Qat QaC QaK QaP.
Open Scope N_scope.
Definition YbI {F}(s:state 64 F)msg:Prop:=forall hp index,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->forall b len,YV index b len ->YU b len msg 176/\forall warm r p k,List.Forall2(YaV s msg)message_access_rows warm ->List.In r warm ->Ybi s hp r ->YV r p k ->YU b len p k.
Theorem Yen1 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns:YFK s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Y7 s bs tx msg fence first owns ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->YbI s msg.
Proof.
intros(h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads) (_&_&_&_&_&_&_&_&_&Fence&_)A B hp index Ptr Nm Ri b len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(YCi s msg warm Warm A B r In).
pose proof(YnV s _ r p k R Piece);lia.
Qed.
End Qg8.
Module Qb3U.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qau Qb2 Qbh Qat QaC QaK QaP Qcy.
Open Scope N_scope.
Import Qg8 QUn QcA Qau Qcy.
Lemma Yen2 {F}(s:state 64 F)msg hp h warm other r:List.Forall2(YaV s msg)message_access_rows warm ->List.Forall2(YaV s msg)message_access_rows other -> (forall q,List.In q warm ->Ybi s hp q) ->List.In r other ->Ybi s h r ->List.In r warm.
Proof.
intros B T R I Live;pose proof(in_map Yq other r I)as Item.
rewrite<-(Ye7M s msg _ _ T),(Ye7M s msg _ _ B)in Item.
apply in_map_iff in Item as(q&Eq&J).
assert(q=r)by(exact(Ya9 s hp h q r(R q J)Live Eq));now subst.
Qed.
Theorem Yen3 {F}(s:state 64 F)msg hp index warm:FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->List.Forall2(YaV s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybi s hp r) -> (forall b k,YV index b k ->YU b k msg 176/\ forall r p n,List.In r warm ->YV r p n ->YU b k p n) ->YbI s msg.
Proof.
intros Name Ready Warm R Apart h ix H N I b k Seg.
assert(ix=index)by(apply(Ya9 s h hp ix index(YaQ s h ix I)(YaQ s hp index Ready));rewrite Name in N;now injection N).
subst ix;destruct(Apart b k Seg)as(M&W);split;[exact M|].
intros rs r p n B In Live S;exact(W r p n(Yen2 s msg hp h warm rs r Warm B R In Live)S).
Qed.
End Qb3U.
Module Qb3V.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qau Qb2 Qbh QaC QaK QaP QdN.
Open Scope N_scope.
Import Qg8 Qau Qb3U Qa8 QaP Qbi.
Lemma Yen4 {F}(s:state 64 F)(hp:word 64)top r q b k:YaD s top q ->Yq q=Yq r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YV q b k ->YV r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
assert(L:exists pos,YdQ s(Yq q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yau q)(table_stride q)(Yc5(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Theorem Yen5 {F}(s t:state 64 F)msg hp top old index warm:YbI s msg ->Yn s hp ->w2n msg+176<=w2n hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq old)) ->YaD s hp old ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq index)) ->YaD t top index ->Yq index=Yq old ->(index=old \/w2n hp<=w2n(array_keys(table_arrays_at index))) ->List.Forall2(YaV s msg)message_access_rows warm ->List.Forall2(YaV t msg)message_access_rows warm -> (forall r,List.In r warm ->Ybi s hp r) ->(forall r,List.In r warm ->Ybi t top r) ->YbI t msg.
Proof.
intros Before Ptr Limit Nm R Nt Rt Addr Origin Ws Wt Ready Now.
apply(Yen3 t msg top index warm Nt Rt Wt Now).
intros b k Seg;destruct(Yen4 t hp top old index b k Rt Addr Origin Seg)as[Old|New].
- destruct(Before hp old Ptr Nm R b k Old)as(M&Groups);split;[exact M|intros r p n I S;exact(Groups warm r p n Ws I(Ready r I)S)].
- split;[right;lia|intros r p n I S;right].
destruct(Ready r I)as(L&W&Wide&Live);destruct(YcI s hp _ _ _ _ Live L Wide p n S);lia.
Qed.
End Qb3V.
Module Qr7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbi QaQ Qfr Qg8 Qb3V Qau Qat Qbs Qae QbO Qbh QwM QdB Qel QkK Qaa QQ QaK QbC Qad Qa8 Qqv Qb2 QZ QaC Qdi Qa0 Qbl QaT QaP.
Open Scope N_scope.
Theorem Yen6 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top offset:offset<=168 ->offset<>152 ->offset<>160 ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbI s msg ->owns fence(w2n first-w2n fence) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbI t msg.
Proof.
intros OffBound NotAA NotAK M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Is Region H Stop Al Span G Dom Byte Keep.
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
destruct Tables as(h&os0&fs0&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YU b k msg 176 ->YC b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YC b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(YcI s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YU;lia|exact C]]. }
assert(BoEq:old=os0).
{ apply(YhX s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhX s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact B].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact T].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaV t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaV s msg row item ->YaV t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yl;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yo by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:Ydd t top owns((old++fresh)++ws0)).
{ apply(Ylx s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
assert(Full:Y7 t bs tx msg fence first owns).
{ exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by(cbn;tauto);assumption. }
assert(Dt:YcW t top dir parts records zones).
{ eapply(Yp7 s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a C;destruct(Yn1 s hp dir parts records zones Dir b k Piece)as(_&_&End).
destruct(proj1 Heat)as(Cover&Rows&Zones).
apply Keep;[destruct C;lia|refine(Away b k a _ C);exact(YCS s hp dir parts records zones msg 176(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rows Zones b k Piece)]. }
assert(Move:forall r,YaD s hp r ->(forall b k a,YV r b k ->YC b k a ->memory t a=memory s a) ->YaD t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaD t top index).
{ apply(Move index Ready);intros b k a S C;pose proof(Ydo s hp index b k Ready S).
apply Keep;[destruct C;lia|exact(Away b k a(proj1(Is hp index H Name Ready b k S))C)]. }
assert(IName:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq index)))by(rewrite G by(cbn;tauto);exact Name).
split;[|exact(Yen5 s t msg hp top index index ws0 Is H ltac:(lia)Name Ready IName Ix eq_refl(or_introl eq_refl)Warm Wt(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))) ].
assert(HeatT:YBY t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split;[exact Wt|]].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))|].
exact(YeZ4 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- eapply Ylx;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Field&Slot)];[now left|right;exists i;split;[exact Field|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Before.
unfold YC;assert(i+8<=72)by(cbn in Field;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Packet HeatT).
Qed.
Theorem YHA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbI s msg ->owns fence(w2n first-w2n fence) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbI t msg.
Proof.
apply(Yen6 s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top 48);lia.
Qed.
Lemma Yzg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->owns fence(w2n first-w2n fence) ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbI s msg ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbI t msg.
Proof.
intros M Mem G Dom Byte Owned(Scan&Ix).
pose proof(proj1 Scan)as(hp&old&fresh&warm&Ptr&Al&Max&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite G).
exact(YHA s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp M Scan Ix Owned Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)G)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qr7.
Module Qb3W.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qme Qcc Qvs QCt Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbT.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qiz Qas QaM QHm Qxa Qlu.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeYP bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\YpK s bs bo arr).
End Stages.
End Qb3W.
Module QYH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QcJ QJ QN QT Qab Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qe3 Qcq Qas Qau QdB Qfw Qa8 QaP QeB Qby QYj Qaw5 Qt8.
Theorem Yen7 {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx:system_builder_geometry en bs tx arr buf floor ->YFw en bo arr oldidx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) -> (forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->Yph t bo(w2n arr+128)[(56,arr);(64,idx)] ->YeAJ t pl rows n bs ->Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->YbT t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor] (h&key&l&owner&old&H&K&L&Cap&Low&Before&End&Gap&Out&Read)Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as<-;rewrite J in L;injection L as<-.
destruct Read as(B&_&Sponge&_&_&Apart&_);rewrite Bs in B;injection B as<-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YeFB t bs pl rows n bo arr tx log buf cell directory floor Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp&os&fs&Hp&_).
destruct(YeF9 t bs pl rows n bo arr tx log buf hp Group Hp Sponge Apart)as(tab&R).
exists idx,hp,(YD bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End QYH.
Module Qb3X.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa7 Qag QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas Qau QdB Qfw Qa8 QaP Qby Qt8 QeD Qa7 Qag.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yen8 k:=if bool_decide(k=strlit "bal_key_buf")then YhP else Ydx.
Example system_catalog_key_checks:forallb(fun k=>forallb(Qag.entry_ok k(Yen8 k))(functions guestAst) &&keeps_key k(Yen8 k)body) [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yen9 {F}(en t:state 64 F)rv:code en=Yi ->evaluate(body,en)=(Some(panSem.Return rv),t) ->forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k.
Proof.
intros C Run k In;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k In)as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yap _ _ Closed(body,en)C Good _ _ Run).
Qed.
End Qb3X.
Module Qkf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc Qag QQ QJ QN QT Qab Qay QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas QcA Qau QdB Qfw Qa8 QaP QeB QZ Qby Qt8 QgF QJ Qab Qae.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QfQ QaQ QaC QbU Qlu Qhj QST QBT Qkx Qo0 Q8o QwX Qb3X Qbv Qiz.
Lemma YenA {F}(s:state 64 F)bs tx msg fence first bo arr owns:Y7 s bs tx msg fence first owns ->owns bo(Ydl bo arr) ->YpK s bs bo arr.
Proof.
intros(h&old&fresh&warm&H&A&Max&BL&TL&Fence&MH&End&Bs&Ts&Bind&Tr&W&Group&_)Own.
assert(Member:forall r,List.In r old ->List.In r((old++fresh)++warm))by(intros r I;apply in_or_app;left;apply in_or_app;now left).
intros hp xs B Ready.
assert(E:xs=old)by(exact(Ywq s hp h bs _ xs old B Bind(fun r I=>YaQ s hp r(Ready r I)) (fun r I=>proj1(proj1 Group r(Member r I))))).
subst xs;intros r I b len S;exact(proj2(proj1 Group r(Member r I))bo _ b len Own S).
Qed.
Lemma Yd3 {F}(s:state 64 F)bs tx msg fence first(owns small:word 64->N->Prop): (forall b len,small b len ->owns b len) ->Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Sub b len S)))].
intros r I;destruct(proj1 Gr r I)as(R&Away);split;[exact R|].
intros b len d size S Reg;exact(Away b len d size(Sub b len S)Reg).
Qed.
Lemma YenB {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp:Yn s hp ->Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YFK s bs pl rows n bo arr tx log buf cell dir floor(w2n hp).
Proof.
intros H(top&parts&records&zones&old&fresh&index&T&D&B&Tr&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Fl&Bound&Regions&_).
unfold Yn in H,T;rewrite H in T;injection T as<-.
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeDR s hp dir parts records zones _ D(N.le_refl _)).
Qed.
Definition YenC:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"].
Example wrapper_key_checks:forallb(fun k=>keeps_key k(Yen8 k)Ybe)YenC=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YenD {F}(s t:state 64 F)packet bs pl rows n bo arr tx log buf ws dir floor msg fence first stop owns:mapped s ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->Ylu bo arr pl rows n bs(fun c=>c=ws)s ->system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns bo(Ydl bo arr) ->Y7 t bs tx msg fence first(Yaj owns packet stop) ->Ym6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) -> (forall a,YgA pl bo a ->memory t a=memory s a) ->Ylu bo arr pl rows n bs(fun c=>c=ws)t/\YpK t bs bo arr.
Proof.
intros M Run(Out&All)Geo Sk J Cover Gap Tables Scan Keep.
pose proof(All ws eq_refl)as(Payload& (idx&Journal) &_).
pose proof(proj1 Payload)as Bs.
pose proof Tables as(hp&old&fresh&warm&H&A&Max&BsEnd&TxEnd&Fence&Msg&Top&Bt&_).
assert(Names:forall k,List.In k YenC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k I)as C.
apply Bool.andb_true_iff in C as(Closed&_).
exact(Yap _ _ Closed(Ybe,s) (proj1 M) ((proj1(forallb_forall _ _))wrapper_key_checks k I)_ _ Run). }
assert(Pay:YeAJ t pl rows n bs).
{ destruct Payload as(_&P&PE&R&RE&Row&Count);split;[exact Bt|].
repeat split;try assumption;unfold Yl;rewrite Keep by(unfold YgA;cbn[List.In];tauto);assumption. }
assert(Fields:Yph t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Journal as(h&key&j&owner&tab&_&_&_&_&_&_&_&_& (Bo&Bound&_&Fields) &_).
split;[rewrite(Yap _ _(proj1 block_output_name_checked) (Ybe,s)(proj1 M)eq_refl _ _ Run);exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact H|pose proof Geo as[_ _ _ Base _ High _];lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&Dom&Read);split;[exact Fit|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yl;rewrite Keep;[exact Read|]. unfold YgA;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto. }
pose proof(Yqf t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(Yd3 t bs tx msg fence first _ _(fun b len P=>match P with or_introl x=>or_introl(Cover b len x)|or_intror x=>or_intror x end)Tables))as Gr.
pose proof(YeFq s t bs pl rows n bo arr tx log buf ws dir floor idx idx(w2n hp)msg fence first Geo Journal Sk Bs J Names Fields Pay Gr(YenB t bs pl rows n bo arr tx log buf ws dir floor packet _ hp H Scan))as Cat.
split;[split;[|intros c ->;exact Cat]|exact(YenA t bs tx msg fence first bo arr _ Tables(or_introl Gap))].
apply(YPu t bo arr pl rows n bs ws _ Cat).
unfold Yl;rewrite Keep by(unfold YgA;cbn[List.In];tauto).
exact(Yedo s bo arr _ Out).
Qed.
End Qkf.
Module Qb3Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavI QaX QaH Qbv QjV Qas Qbs Qdl QbU QaC Qvz Qb2 QZ QU Qab Qac QQ QJ.
Open Scope N_scope.
Import Qkx QaQ Q7F Qkq Qb3R.
Theorem YenE {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpJ s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,let more:=Yaj owns packet stop in let Inv:=fun u=>Y7 u bs tx msg fence first more/\ Ym6 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\table_heap_frame s en packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en/\ (Inv mid ->Inv t/\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeDe s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(Y9n s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(Ygz mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr&Cat).
destruct(Yema post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G&C&Words).
split;[exact(Ygz last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
intros a End;change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qb3Y.
Module Qb3Z.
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
Import Qbv QxA QjV Qd8 Qpk Qul QDW QZ3 Qgq QaX QaM Qgb Qba Qae Qbs Qb2 QjP QaH QZ QTX QU Qad QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb3R QaQ Qkx Qdl Qvz QbU.
Theorem YenF {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:mapped s ->Ya s(strlit "msg")msg ->YpJ s msg ->Yl s msg 24=Word ptr ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route last stop,reached Ybe s YdR route/\evaluate(YdR,route)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya route(strlit "msg")msg/\Yl route msg 24=Word ptr/\ Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ table_heap_frame s route packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\Y7 route bs tx msg fence first(Yaj owns packet stop) /\ Ym6 route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(Yhc _ _ _ _(proj1 YrY)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y7m _ _ _ _ _ Path)as Steps;change(follows_route Ypn YhK s YdR route)in Steps.
destruct(YRW s route YdR msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQi(strlit "out")YdR ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(Ykp _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(Yza s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YMP s route YdR packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBi key(Reflected key In)s route YdR packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbJ _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
exact(Y9n s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End Qb3Z.
Module Qj5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG QY Qab QU Qbv Qxa Qb3W Qb3Y QaC QaQ Qdl QbU QjV Qas Qt8 Qvz Qkx QfQ QaP Qbs Qae QJ Qay QZ Qiz QaH Qhj Qby QaV Qa5 QQ Qac Qb3Z Qkq Qat Qb2.
Open Scope N_scope.
Definition Yi6 pl bo a:=YgA pl bo a \/YC bo 72 a.
Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydl bo arr)).
Definition YenG(s:state 64 F)msg ptr tx log buf dir floor fence first:=Ya s(strlit "msg")msg/\YpJ s msg/\Yl s msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\ system_builder_geometry s bs tx arr buf floor/\ FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ YaW s bs tx msg fence first(regions tx log buf fence first) /\ YgD s bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Definition wrapper_packet_origin p(en:state 64 F)msg packet:=exists site ls ret,let entry:=set_locals ls(dec_clock site)in reached QG.entry_call start YcQ site/\ QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord packet)),ret) /\lower<=clock ret/\ Ya entry(strlit "msg")msg/\Yn entry packet/\reached Ybe entry p en.
Definition YenH(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,let owns:=Yaj regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin Yco en msg packet ->reached QG.entry_call start Yco en ->evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Definition YenI(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,let owns:=Yaj regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin YdR route msg packet ->reached QG.entry_call start YdR route ->evaluate(YdR,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybe entry YdR route ->registered route ->registered last/\forall a,watch a ->memory last a=memory route a.
Theorem YenJ(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):let s:=set_locals ls(dec_clock site)in mapped start ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->Ya s(strlit "msg")msg ->YpJ s msg ->Yl s msg 24=Word ptr -> (ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yn s packet -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) -> (forall a,watch a ->w2n a+8<=w2n packet) -> (sourceBase<=w2n ptr ->YenH s msg tx log buf dir floor fence first owns watch) ->YenI s msg tx log buf dir floor fence first owns watch ->exists stop,Y7 ret bs tx msg fence first(Yaj owns packet stop) /\ Ym6 ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\ forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process Create.
assert(Visit:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybe s p en ->wrapper_packet_origin p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(YenF s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Layout&Keys&Init).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)End ltac:(lia)Msg Target Out Room Span Before Layout Keys To Init)as(Last&Keep).
destruct(Ygz last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr&Scan).
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yj ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(YenE s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Cover Ms Named Region Cell Low Tables Cat Run)as(en&mid&frame&stop&To&Body&Msg&Room&Span&Layout&Keys&Init&Finish).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End&Keep).
destruct(Finish End)as((Returned&Scan) &Tail).
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.
End Wrapper.
End Qj5.
Module Qb3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab Qdu QWM Qao QJ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Import QcF Qj5.
End Qb3a.
Module QSR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q26 QbD Qdu Qaj Qac QQ QJ Qaq.
Open Scope N_scope.
Theorem Y1X {F} root(start:state 64 F) (P:state 64 F->Prop)leaf allow p:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->Yej root start P q) -> (forall site f args,allow f=true ->YN site f args ->YcR root start P site f args) ->Ye8 leaf allow p=true ->Yej root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun s:state 64 F=>exists u,mapped u/\P u/\Yx s=Yx u/\memaddrs s=memaddrs u/\be s=be u).
assert(Get:forall s,Live s ->P s)by(intros s(u&Mu&Pu&E&D&B);exact(Move u s Mu E D B Pu)).
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:Yej root start Live p).
{ refine(YdC5 root start Live _ leaf _ allow _ M p Check).
- intros x y E D B(u&Mu&Pu&H&A&O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros q Ok x r y At L Run Flow;apply(Pack y(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))).
exact(Leaves q Ok x r y At(Get x L)Run Flow).
- intros site f args Ok Here x body ls rt r y At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack y(YI _ _ _ _ Run(Mx:mapped(set_locals ls(dec_clock x))))).
exact(Calls site f args Ok Here x body ls rt r y At(Get x L)Enter Run Flow). }
intros x r y At Px Run Flow;apply Get;exact(Plan x r y At(Pack x(path_mapped _ _ _ _ M At)Px)Run Flow).
Qed.
End QSR.
Module Qb3b.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qbr.
Import Parameters SourceSemantics.
Import QhN Qa2 ProtectedGlobal Qbr.
Import Q6R Q75 QWJ Qa6 Qgn QfR QtJ QbL Q9A Qbo Qmz Qa0b Qx5 QnA QaO.
Definition YenK(a1 a2:exp 64):prog 64:=panLang.Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")[a1;a2].
Definition YenL g1 rest1 g2 er ea:prog 64:=If g1(Seq(YenK(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))rest1) (If g2(YenK(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea)).
Example after_tx_alloc_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 e2 sh3 e3 g1 rest1 g2 er ea st3a st3b eg ega,YRj=Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1(Dec(strlit "t")sh2 e2(Dec(strlit "nfields")sh3 e3(Seq(YenL g1 rest1 g2 er ea) (Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbDW)))))))) /\QaO.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "top")rest1=true/\arena_check decoder_arenas(panLang.Call mr(strlit "memzero")ma)=true/\arena_check decoder_arenas(YenL g1 rest1 g2 er ea)=true/\call_global_check heap_key(enabled YbDT)(panLang.Call mr(strlit "memzero")ma)=true/\call_global_check heap_key(enabled YbDT)(YenL g1 rest1 g2 er ea)=true.
Proof. do 21 eexists;split;[reflexivity|vm_compute;repeat split]. Qed.
Example rlp_decoder_shape:exists er ea sh e,Yz1=Seq(If(Cmp asm.Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))(Raise er ea)panLang.Skip)(Dec(strlit "b0")sh e YbDV).
Proof. do 4 eexists;reflexivity. Qed.
Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_dec {F}mk target(u:state 64 F)k sh e b s:caller_path mk target u(Dec k sh e b)s ->mk(Dec k sh e b)=false ->exists v,eval s e=Some v/\caller_path mk target u b(set_var k v s).
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma YUv {F}mk target(u s:state 64 F):caller_path mk target u target s ->mk target=true ->u=s.
Proof. intros P Mk;inversion P;subst;congruence. Qed.
Lemma YenM {F}(s t:state 64 F)a1 a2 st rm:mapped s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->evaluate(YenK a1 a2,s)=(None,t) ->exists v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAq st rm v.
Proof.
intros M E1 E2 E;destruct(Ydgz _ _ _ _ _ E)as(b&ls&rt&v&z& (vs&A&L&_) &Run& ->).
cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as<-.
rewrite(proj1 M)in L.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YaAs st rm b ls rt(dec_clock s)z v M L Run)].
Qed.
Lemma YenN {F}(s t:state 64 F)src n g1 rest1 g2 er ea:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->QaO.framed(strlit "top")rest1=true ->evaluate(YenL g1 rest1 g2 er ea,s)=(None,t) ->exists st rm v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAq st rm v/\ ((st=src+n2w 1/\rm=n-n2w 1)%w \/(st=src/\rm=n)).
Proof.
intros M Ps Ls Fr E;unfold YenL in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g1)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya2 _ _ _ _ E)as(u&C&R).
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
destruct(YenM s u _ _ _ _ M E1 E2 C)as(v&Tv&Fv).
exists(src+n2w 1)%w,(n-n2w 1)%w,v;split;[rewrite(QaO.Ybf _ rest1 Fr _ _ _ R Logic.I);exact Tv|split;[exact Fv|left;split;reflexivity]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g2)as[[[w2]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w2=n2w 0))).
+destruct(YenM s t(Var Local(strlit "p"))(Var Local(strlit "len"))src n M Ps Ls E)as(v&Tv&Fv).
exists src,n,v;split;[exact Tv|split;[exact Fv|right;split;reflexivity]].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s ea);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Example tx_alloc_keys:prefix_target(Yfv "tx")[strlit "p";strlit "len"]Yz1=Some(DecCall(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YRj).
Proof. reflexivity. Qed.
Example tx_alloc_heap:call_global_check heap_key(enabled YbDT)(before_mark(Yfv "tx")Yz1)=true.
Proof. vm_compute;reflexivity. Qed.
Example slices_marked:Yfv "lst" YbDW=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YenO {F}(s:state 64 F)arr c lo hi lo' hi':YsE s arr c lo hi ->lo'<=lo ->hi<=hi' ->YsE s arr c lo' hi'.
Proof. intros D L H j J;destruct(D j J)as(p&m&Dd&A&B&C);exists p,m;split;[exact Dd|lia]. Qed.
Lemma guard_skip {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.
  End Qb3b.
Module Qb3c.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QfC Q4U Qaa QQ Qaj QcZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 QaN Qgn QfR Qar QtJ QbL Qn5 Q9A Q1Y Qbo Qmz Qhz Qgb QaO.
Import alignment.
Import list.
Import QaXU Qr0 QbL.
Local Opaque evaluate.
Definition narrow(x:varname):bool:=existsb(fun n=>bool_decide(n=x))[strlit "v";strlit "w";strlit "data"].
Definition small(x:varname)(sh:shape):bool:=negb(narrow x) || (panProps.is_wf_shape_nil sh&& (size_of_shape sh<=? 24)).
Lemma YenP:forallb(YcMN small)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YenQ {F} name sh e p(s t:state 64 F):evaluate(Dec name sh e p,s)=(None,t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(None,u) /\t=YcU s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:B;[|discriminate]. apply bool_decide_spec in B. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists v,u;auto.
Qed.
Lemma shaped_bind {F} name sh f es p(s t:state 64 F):evaluate(DecCall name sh f es p,s)=(None,t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\ evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\t=YcU s u name.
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
Lemma YenR(ws:list(word_lab 64))addr m m':mem_stores addr ws ordinaryDomain m=Some m' ->forall a,w2n addr+8*list.LENGTH ws<=w2n a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m E a Above;cbn[mem_stores]in E.
- injection E as<-;reflexivity.
- unfold mem_store in E;destruct(classical_dec(pred_set.IN addr ordinaryDomain))as[inside|];[|discriminate].
destruct(YCC _ inside)as[_ room];change(w2n addr+8<=33806089704)in room.
cbn[list.LENGTH]in Above.
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8).
{ unfold word_add;rewrite w2n_n2w;change(w2n(byte.bytes_in_word:word 64))with 8;rewrite N.mod_small;[lia|change(w2n addr+8<18446744073709551616);lia]. }
rewrite(IH _ _ E a ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Lemma YenS {F}(s t:state 64 F)e value addr v:mapped s ->eval s e=Some(ValWord addr) ->eval s value=Some v ->evaluate(Store e value,s)=(None,t) ->globals t=globals s/\forall a,w2n addr+8*list.LENGTH(flatten v)<=w2n a ->memory t a=memory s a.
Proof.
intros M A V E;split;[exact(proj2(Ybm _ _ _ _ E))|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E.
cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection E as<-|discriminate];exact(YenR _ _ _ _ W).
Qed.
Lemma Y2U {F}(s t:state 64 F)e value:evaluate(Store e value,s)=(None,t) ->exists v,eval s value=Some v.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[a]| |]|];try discriminate E;destruct(eval s value)as[v|];[eauto|discriminate E].
Qed.
Definition YenT {F}(pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->Ys9 small s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaI t hp fp sp/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Lemma field_read {F} p:Ymw no_reads p=true ->@YenT F p.
Proof.
intros Q s t tx hp fp sp M W P O T Room E;pose proof(Ygp _(@YhH F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaI;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma YenU{A}(l m:list A):list.LENGTH(l++m)=list.LENGTH l+list.LENGTH m.
Proof. induction l as[|x l IH];cbn[list.LENGTH app];[reflexivity|rewrite IH;lia]. Qed.
Lemma YenV(vs:list(panSem.v 64))(x:panSem.v 64):In x vs ->list.LENGTH(flatten x)<=list.LENGTH(flatten(RStruct vs)).
Proof.
induction vs as[|y vs IH];intros I;[destruct I|];cbn[flatten list.MAP]in*;cbn[List.concat];rewrite YenU.
destruct I as[<-|I];[lia|specialize(IH I);lia].
Qed.
Lemma YenW {F}(s:state 64 F)x(v:panSem.v 64):Ys9 small s ->narrow x=true ->FLOOKUP(locals s)x=Some v ->list.LENGTH(flatten v)<=24.
Proof.
intros W N X;pose proof(W x v X)as Sm;unfold small in Sm;rewrite N in Sm;cbn[negb orb]in Sm.
apply andb_true_iff in Sm as(Wf&Sz);apply N.leb_le in Sz;rewrite(length_flatten_eq_size_of_shape v Wf);exact Sz.
Qed.
Lemma YenX {F} off x:off+192<=400 ->narrow x=true -> @YenT F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(Var Local x)).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y2U _ _ _ _ E)as(v&X);change(FLOOKUP(locals s)x=Some v)in X.
destruct(YenS s t _(Var Local x)(tx+n2w off)%w v M(Ybg _ _ _ _ T)X E)as(G&Keep).
pose proof(YenW s x v W Nx X)as Len.
split;[unfold YaI;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yo by lia;lia.
Qed.
Lemma YenY {F} off x i:off+192<=400 ->narrow x=true -> @YenT F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(RField i(Var Local x))).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y2U _ _ _ _ E)as(c&V).
pose proof V as V';cbn[eval]in V';destruct(FLOOKUP(locals s)x)as[d|]eqn:X;[|discriminate V'].
destruct d as[w0|vs|nm fl];try discriminate V'.
destruct(i<?list.LENGTH vs)eqn:Li in V';[injection V' as<-|discriminate V'].
apply N.ltb_lt in Li.
pose proof(YenW s x _ W Nx X)as Len.
assert(LL:N.of_nat(length vs)=list.LENGTH vs)by(clear;induction vs as[|y vs IH];cbn[length list.LENGTH];[reflexivity|rewrite<-IH;lia]).
assert(Ln:(N.to_nat i<length vs)%nat)by lia.
assert(Cl:list.LENGTH(flatten(EL i vs))<=24).
{ rewrite EL_nth by exact Li;pose proof(YenV vs _(nth_In vs ARB Ln))as Q;lia. }
destruct(YenS s t _ _(tx+n2w off)%w _ M(Ybg _ _ _ _ T)V E)as(G&Keep).
split;[unfold YaI;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yo by lia;lia.
Qed.
Lemma YenZ {F} p q:QaO.framed tx_key p=true ->decls_good small p=true -> @YenT F p ->@YenT F q ->@YenT F(Seq p q).
Proof.
intros K D L R s t tx hp fp sp M W P O T Room E;destruct(Ya2 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M W P O T Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(QaO.Ybf _ _ K _ _ _ Part Logic.I);exact T).
pose proof(YcMV small YenP(p,s)(proj1 M)D W _ _ Part)as Wu.
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Wu Pu O Tu Room End)as(Pt&Ct).
split;[exact Pt|intros a L1 L2;rewrite(Ct a L1 L2);apply Cu;assumption].
Qed.
Lemma Yena {F} e p q:@YenT F p ->@YenT F q ->@YenT F(If e p q).
Proof.
intros L R s t tx hp fp sp M W P O T Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M W P O T Room E)|apply(R _ _ _ _ _ _ M W P O T Room E)].
Qed.
Lemma field_decl {F} key sh e p:key<>tx_key ->small key sh=true ->@YenT F p ->@YenT F(Dec key sh e p).
Proof.
intros Ne Sk IH s t tx hp fp sp M W P O T Room E;destruct(YenQ _ _ _ _ _ _ E)as(v&u&_&Sh&Run& ->).
assert(Wv:Ys9 small(set_var key v s))by(apply(YcMQ small _ key v W);rewrite<-Sh;exact Sk).
apply(IH(set_var key v s)u tx hp fp sp M Wv P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact Room|exact Run].
Qed.
Lemma Yenb {F} key f args:@frame_call F f ->@YenT F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M W P O T Room E;destruct(Yql _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtJ.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a L1 L2;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Lemma Yenc {F} key shape f args q:key<>tx_key ->small key shape=true ->@frame_call F f ->@YenT F q -> @YenT F(DecCall key shape f args q).
Proof.
intros Ne Sk Callee IH s t tx hp fp sp M W P O T Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Sh&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtJ.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Wb:Ys9 small bound)by(apply(YcMQ small _ key val W);rewrite Sh;exact Sk).
destruct(IH bound last tx hp fp sp Mm Wb Q O Tb Room Body)as(Pt&Clean).
split;[exact Pt|intros a L1 L2;change(memory last a=memory s a);rewrite(Clean a L1 L2);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Theorem Yend {F}:@YenT F(before_mark YbCf YKE).
Proof.
cbv[YKE YbDW YRj YbDU YbDV prefix_target Yfv YbCf Yz1 Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply field_read;reflexivity|apply YenX;[vm_compute;congruence|reflexivity]|apply YenY;[vm_compute;congruence|reflexivity]|apply YenZ;[reflexivity|vm_compute;reflexivity| |]|apply Yena|apply field_decl;[discriminate|vm_compute;reflexivity|]|apply Yenb;first[exact(@Ycq3 F)|exact(@Ycq2 F)|exact(@YbBu F)|exact(@Ycq4 F)]|apply Yenc;[discriminate|vm_compute;reflexivity|exact(@Ycq5 F)|]].
Qed.
End Qb3c.
Module Qb3d.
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
Import QxD QN QT QJ QQ Qak Qac Qab Qbn QdK Qb0j QaP Qad Qae QlD Q8c Qec QaZ QU QaM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yene {F}(s t:state 64 F)r:mapped s ->evaluate(YAf,s)=(r,t) ->YaZ r ->exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let mid:=set_var(strlit "daddr")val(set_locals(locals s)z)in child_run YAf s Ybex mid/\ evaluate(Ybex,mid)=(r,last) /\Yj t=Yj last.
Proof.
intros M E Flow;unfold YAf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(Ybex,_))as[o last]eqn:Rest in E;injection E as<- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply continuation_run;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as<- <-;destruct(YcN s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.
Lemma Yenf {F}(s t:state 64 F)r:mapped s ->evaluate(Ybex,s)=(r,t) ->YaZ r ->exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")Ybeu b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yj mid=Yj z/\ evaluate(Ybev,s)=(None,mid) /\evaluate(Yld,mid)=(r,t).
Proof.
intros M E Flow;unfold Ybex in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ybev,s))as[o mid]eqn:C in E.
assert(Out:YaZ o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
pose proof C as Run;unfold Ybev in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")Ybeu b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];injection Run as<- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as<- <-;destruct(YcN s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Import Qac4 Qbb.
Theorem Yeng {F}(s t:state 64 F)hp r:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YAf,s)=(r,t) ->YaZ r ->exists mid last,reached YAf s Yld mid/\Ya mid(strlit "daddr")hp/\ evaluate(Yld,mid)=(r,last) /\Yj t=Yj last/\ Yn mid(Yab hp(n2w 24)) /\w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yy/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\ memaddrs mid=memaddrs s/\be mid=be s/\YdV s mid(w2n hp)20.
Proof.
intros M H Max Eval Flow.
destruct(Yene s t r M Eval Flow)as(b&ls&rt&val&z&last&En&Alloc&Edge&Tail&End).
destruct(Yeiz s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
set(entry:=set_var(strlit "daddr")(ValWord hp)(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Me.
destruct(Yenf entry last r Me Tail Flow)as(p&loc&sh&v&fin&mid&Call&Copy&Fr&Copied&Rest).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Call as(vs&A&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
pose proof(YOD(set_locals loc(dec_clock entry))fin _(proj1 Me)Copy)as G.
assert(Gl:globals mid=globals z)by(exact(eq_trans(f_equal(@globals _ _)Fr)G)).
pose proof(evaluate_invariants _ _ _ _ Copy)as(D&_&B&_).
assert(Reached:reached YAf s Yld mid)by(eapply reached_child;[exact Path|exact(seq_right_run _ _ _ _ Copied)]).
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Dst:Ya entry(strlit "daddr")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Named:Ya mid(strlit "daddr")hp)by(unfold Ya;rewrite(proj1(YyH _ _ _ _ Copied));exact Dst).
exists mid,last;split;[exact Reached|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yn;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[exact(eq_trans(f_equal(@memaddrs _ _)Fr)(eq_trans D Dom))|split;[exact(eq_trans(f_equal(@be _ _)Fr)(eq_trans B Byte))|]]].
destruct(Yd6t entry mid hp Me Dst ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copied)as(_&_&Around).
intros a Away;rewrite(Around a Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qb3d.
Module Qb3e.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbD QFP Qaj QJ Qaq QT QdO QQ Qab Qac QTX.
Fixpoint site_invariant_check(leaf:prog 64->bool)(callee:prog 64->funname->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b|If _ a b=>site_invariant_check leaf callee a&&site_invariant_check leaf callee b|While _ b=>ordinary_with_bytes b&&site_invariant_check leaf callee b|Dec _ _ _ b=>site_invariant_check leaf callee b|DecCall _ _ f _ b=>callee p f&&site_invariant_check leaf callee b|Call(Some(dst,None))f _=>local_destination dst&&callee p f|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Hypothesis leaves:forall p,leaf p=true ->Yej root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YN p f args ->YcR root start P p f args.
Theorem Yenh p:site_invariant_check leaf callee p=true ->Yej root start P p.
Proof.
induction p;cbn[site_invariant_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YbN8;[exact same|auto].
- rewrite andb_true_iff;intros(A&B);apply YbN6;auto.
- rewrite andb_true_iff;intros(A&B);apply YbN7;auto.
- rewrite andb_true_iff;intros(K&B);apply YbND;[exact same|exact K|auto].
- lazymatch goal with|-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L&K);apply YbNA;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q);apply YbN9;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.
Theorem Yeni {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow p:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->Yej root start P q) -> (forall site f args,allow site f=true ->YN site f args ->YcR root start P site f args) ->site_invariant_check leaf allow p=true ->Yej root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun x:state 64 F=>exists u,mapped u/\P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Live x ->Live y).
{ intros x y G(u&Mu&Pu&Du&Bu&Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At(u&Mu&Pu&Du&Bu&Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:Yej root start Live p).
{ refine(Yenh root start Live Same _ _ _ _ p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YI _ _ _ _ E Mx)).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Leaves q Leaf x r t At(Get q x At Prior)E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Calls q f args Test Here x b ls rt r t At(Get q x At Prior)Enter E Flow). }
intros x r t At Px E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Run x r t At(Pack x Mx(reached_byte_order _ _ _ _ At)Px)E Flow)as(u&Mu&Pu&Du&Bu&G).
apply(Move u t Mu G);[rewrite Du,(proj2 M),(proj2(YI _ _ _ _ E Mx));reflexivity|rewrite Bu;exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At))|exact Pu].
Qed.
End Qb3e.
Module QCx.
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
Import Qhx QG QJ QT QN QaA QfO Qbn Qdm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ylm field:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")(table_arguments field).
Definition Yenj field(q:prog 64):bool:=match q with|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "htab_set") &&YcO0 field args|_=>false end.
Definition Yenk q:=existsb(fun field=>Yenj field q)[Ytp;block_reads;transaction_code;warm_addresses].
Lemma Yenl q:Yenk q=true ->exists field,q=Ylm field.
Proof.
intros Pass;apply existsb_exists in Pass as(field&_&P);exists field.
unfold Yenj in P;repeat match type of P with context[match ?v with _=>_ end]=>destruct v;try discriminate P end.
apply andb_true_iff in P as(Fn&Args);apply bool_decide_spec in Fn;apply YcO2 in Args;subst;reflexivity.
Qed.
Lemma YSD {F} tab(s t:state 64 F)r:code s=Yi ->evaluate(Ylm tab,s)=(r,t) ->YaZ r ->exists p ls rt rv z,QJ.entry_call s(strlit "htab_set")(table_arguments tab)p ls rt/\ evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\t=set_locals(locals s)z.
Proof.
intros C E Flow.
assert(Norm:normal_or_return r).
{ destruct r as[[| | | |v|tag v|]|];try contradiction;try exact I.
change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yj1(Ylm tab,s)C ltac:(destruct tab;vm_compute;reflexivity)_ _ E v eq_refl). }
destruct(YbM _ _ _ _ _ E Norm)as(vs&p&ls&rt&rv&z&A&L&B& -> &End).
exists p,ls,rt,rv,z;split;[exists vs;split;[exact A|split;[exact L|exact(Ykz _ _ _ _ E)]]|auto].
Qed.
End QCx.
Module QDi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbs QZ Qaa.
Open Scope N_scope.
Definition YsN {F}(s:state 64 F)(msg bs:word 64):=exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\ Yl s msg 24=Word ptr/\Yl s msg 32=Word ptr.
Lemma Yenm {F}(s t:state 64 F)msg bs hp stop:YsN s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YsN t msg bs.
Proof.
intros(ptr&Lo&Hi&A&B)Frame Room;exists ptr;split;[exact Lo|split;[exact Hi|]].
unfold Yl in*;split;rewrite(table_older_words _ _ _ _ Frame);try assumption;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QDi.
Module Qb3f.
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
Import QJ Qaq QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhx QU ProtectedGlobal Qbe.
Import Qbp QlA QbL QCZ Qbv Qc2 QDi QhA QND Qaai Qa9t Qav QZ.
Definition Y0p(q:prog 64):=match q with|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "recipient") && (bool_decide(name=strlit "is_account_alive") ||bool_decide(name=strlit "ext_code_of")) |_=>false end.
Definition Yenn:=DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd2X] (Seq(If Yd2d Yd2c panLang.Skip)YHy).
Example recipient_reads_scoped:forallb(YaF Y0p Ype)(functions guestAst)=true/\ scoped_slot(strlit "recipient")Y0p Ype Yenn=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yeno {F}(en u:state 64 F)ev msg bs q f args:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->YsN en msg bs ->reached YaM en q u ->YN q f args ->Y0p q=true ->exists ptr,Ya u(strlit "recipient")ptr/\sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs.
Proof.
intros C Ev D Link(ptr&Low&High&Target&Dest)Visit Here Mark.
rewrite dispatch_reads_message in Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- &_)|(p&t&First&Tail)];[contradiction|].
inversion First;subst;pose proof(Ye4 en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _|- _=>rewrite Read in E;injection E as<- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaT).
assert(Zero:forall w,eval s YM3=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal Y1Z(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y1Z)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJV s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yl en msg 24=Word v)in T;rewrite Target in T;injection T as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0055.QND.Yd2e _ _ _ _ _ _ _ _ Zero Here Tail)as(R1&_).
destruct(Ya5 _ _ _ _ R1)as[(<- &_)|(b&cur&Bind&R2)];[contradiction|].
inversion Bind;subst.
lazymatch goal with Sh:One=shape_of ?x,E:eval _ Yd2b=Some ?x|- _=>destruct(YfD x(eq_sym Sh))as(w& ->);destruct(YJV s _ 32 w E)as(m&Word' &Cell)end.
unfold Ya in M,Word';rewrite M in Word';injection Word' as<-.
change(Yl en msg 32=Word w)in Cell;rewrite Dest in Cell;injection Cell as<-.
exists ptr;split;[|auto];unfold Ya.
rewrite(YbRC(strlit "recipient")Y0p Ype(proj1 recipient_reads_scoped)Yenn(proj2 recipient_reads_scoped) (set_var(strlit "recipient")(ValWord ptr)s)u q C R2 Mark).
apply YaT.
Qed.
End Qb3f.
Module Qb3g.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaO Qav.
Local Opaque Yi evaluate.
Import words.
Import extra.
Import Qyn QCx Qhx QhA Qbw QU QG Qak.
Local Abbreviation addr:=(strlit "addr").
Definition read_mark q:=Yenj Qhx.Ytp q||Yenj block_reads q.
Definition read_helpers:=map strlit["ext_code_of";"is_account_alive";"get_account";"get_account_optional";
"get_pre_state_account";"get_pre_state_account_optional";"record_pre_state_read";"account_has_storage";"account_deployable"].
Definition Yenp f:=existsb(fun k=>bool_decide(k=f))read_helpers.
Definition Yenq f:=(Ype f||YcvA f) &&negb(Yenp f).
Definition Yenr(args:list(exp 64)):=match args with|[Var Local k]=>bool_decide(k=addr) |_=>false end.
Definition Yens f args:=Yenq f|| (Yenp f&&Yenr args).
Fixpoint read_path_check(p:prog 64) :=match p with|Dec name _ _ q=>negb(bool_decide(name=addr)) &&read_path_check q|Seq a b=>framed addr a&&read_path_check a&&read_path_check b|If _ a b=>read_path_check a&&read_path_check b|While _ b=>framed addr b&&read_path_check b|DecCall name _ f args q=>negb(bool_decide(name=addr)) &&Yens f args&&read_path_check q|Call(Some(_,Some _))_ _=>false|Call _ f args=>Yens f args|_=>true end.
Example read_helpers_closed:forallb(YaF read_mark Yenq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yent f:=match FLOOKUP Yi f with|Some([(key,One)],(p,sh))=>bool_decide(key=addr) &&read_path_check p|_=>false end.
Example read_helpers_checked:forallb Yent read_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yenu f:Yenp f=true ->exists p sh,FLOOKUP Yi f=Some([(addr,One)],(p,sh)) /\read_path_check p=true.
Proof.
intros Name;unfold Yenp in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof read_helpers_checked as All;rewrite forallb_forall in All;specialize(All f In).
unfold Yent in All.
destruct(FLOOKUP Yi f)as[[params[p sh]]|];try discriminate All.
destruct params as[|[key shape]rest];try discriminate All;destruct rest;destruct shape;try discriminate All.
apply andb_true_iff in All as[Eq Check];apply bool_decide_spec in Eq;subst key;eauto.
Qed.
Lemma Yenv {F}(x:state 64 F)f body ls rt w key:code x=Yi ->Ya x key w ->Yenp f=true ->QJ.entry_call x f[Var Local key]body ls rt ->read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name(vs&A&L&Tick).
destruct(Yenu f Name)as(p&sh&Fn&Check).
cbn[extra.OPT_MMAP eval]in A;rewrite Word in A;injection A as<-.
rewrite C in L;destruct(Yeb f addr _ body ls rt p sh Fn L)as(v&E&Local& ->).
injection E as<-;exact(conj Check Local).
Qed.
Lemma Yenw {F}(x:state 64 F)f args body ls rt w:code x=Yi ->Ya x addr w ->Yenp f=true ->Yenr args=true ->QJ.entry_call x f args body ls rt ->read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name Arg;destruct args as[|e rest];[discriminate Arg|].
destruct e;try discriminate Arg.
cbn[Yenr]in Arg;match type of Arg with context[match ?where_ with _=>_ end]=>destruct where_;try discriminate Arg end.
destruct rest;try discriminate Arg.
apply bool_decide_spec in Arg;subst;exact(Yenv x f body ls rt w addr C Word Name).
Qed.
Lemma Yenx {F}(x:state 64 F)f args body ls rt w:code x=Yi ->Ya x addr w ->Yens f args=true ->QJ.entry_call x f args body ls rt ->excludes_site read_mark Yenq body=true \/(read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w).
Proof.
intros C Name E En;apply orb_true_iff in E as[Out|Known].
- left;exact(YeP _ _ read_helpers_closed _ _ _ _ _ _ C En Out).
- apply andb_true_iff in Known as[H A];right;exact(Yenw x f args body ls rt w C Name H A En).
Qed.
Theorem Yeny {F} root(start:state 64 F)w:code start=Yi ->read_path_check root=true ->Ya start addr w ->forall target s,reached root start target s ->read_mark target=true ->Ya s addr w.
Proof.
intros Code Checked Named target s Reach Observe.
assert(Path:excludes_site read_mark Yenq target=true \/ (read_path_check target=true/\Ya s addr w)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YAN _ _ read_helpers_closed _ _ _ _ C Step Closed)|].
destruct Step;cbn[read_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. unfold Ya in*;rewrite(Ybf _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- destruct kind as[[dst[handler|]]|];[discriminate Check| |];eapply Yenx;eauto.
- eapply Yenx;[exact C|exact Bound| |eassumption];tauto.
- right;split;[tauto|exact Bound].
- right;split;[cbn[read_path_check];apply andb_true_iff;tauto|].
unfold Ya in*;rewrite(Ybf _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaU _ _ read_helpers_closed target s target s(YJ _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.
Example deploy_read_path:read_path_check(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb3g.
Module Qb3h.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qak QxD Qb3g QJ Qaf QCx Qhx Qa9t Qav QN QT QbU Qd6 QacN QhA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yenz(q:prog 64):=match q with|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "daddr") &&bool_decide(name=strlit "ext_code_of") |_=>false end.
Example delegated_key_call_check:forallb(YaF Yenz Ype)(functions guestAst)=true/\ scoped_slot(strlit "daddr")Yenz Ype Yld=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yeo0 {F}(copied u:state 64 F)q key:code copied=Yi ->Ya copied(strlit "daddr")key ->reached Yld copied q u ->Yenz q=true ->Ya u(strlit "daddr")key.
Proof.
intros C Word At Mark;unfold Ya.
rewrite(YbRC(strlit "daddr")Yenz Ype(proj1 delegated_key_call_check)Yld(proj2 delegated_key_call_check)copied u q C At Mark);exact Word.
Qed.
Theorem Yeo1 {F}(copied u a:state 64 F)q body ls rt tab key top owns:code copied=Yi ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n top ->reached Yld copied q u ->Yenz q=true ->QJ.entry_call u(strlit "ext_code_of")[Var Local(strlit "daddr")]body ls rt ->reached body(set_locals ls(dec_clock u))(Ylm tab)a -> (tab=Ytp \/tab=block_reads) ->Ya a(strlit "addr")key/\Yca 20(Yaj owns key top)key.
Proof.
intros C D Al Fit At Mark En It Cases.
pose proof(Yeo0 copied u q key C D At Mark)as Word.
pose proof(YJ _ _ C _ _ At)as Cu.
destruct(Yenv u(strlit "ext_code_of")body ls rt key(strlit "daddr")Cu Word eq_refl En)as(Check&Bind).
split.
- apply(Yeny body(set_locals ls(dec_clock u))key Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
- split;[pose proof(w2n_lt top);lia|exact(YsX key top owns Al Fit)].
Qed.
End Qb3h.
Module QPL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QfZ Qbc Qdu QWM Qao QJ QG QN QT Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qj5 QfQ QhA QEB Qv5 QcF Qb0j QlD Qb2 Qa2 QxD.
Definition Yeo2 p:=Yme p|| (YYb p||Y5t p).
Definition Yeo3 f:=YbRn f||bool_decide(f=strlit "alloc") ||arithmetic_reader 8 f.
Definition outside_copy f:=Yeo3 f&&negb(bool_decide(f=strlit "memcpy")).
Definition copy_leaf(p:prog 64):=YW0 p&&bool_decide(p=YAf).
Definition dispatch_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Definition Yeo4 p:=forallb(fun key=>call_global_check key(preserves_key key 4)p)(strlit "heap_ptr"::dispatch_names).
Example fee_names_checked:Yeo4(Yh guestFn_charge_gas)=true/\Yeo4(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yeo5 {F}(x z:state 64 F)f args body ls rt r:code x=Yi ->Yp2 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->forall key,List.In key(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)key=FLOOKUP(globals x)key.
Proof.
intros C Fee(vs&Args&Lookup&Tick)Run key I.
assert(Check:Yeo4 body=true).
{ unfold Yp2 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- pose proof(Yak x _ _ _ _ _ _ _ _ C(eq_refl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))Lookup)as ->;exact(proj1 fee_names_checked).
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;exact(proj2 fee_names_checked). }
unfold Yeo4 in Check;rewrite forallb_forall in Check.
exact(YbN key _(YbK key 4)body(Check key I)(set_locals ls(dec_clock x))z r C Run).
Qed.
Import Qb3e Qb3f Qb3h.
Definition Yeo6(q:prog 64):=match q with|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account") |_=>false end.
Definition Yeo7(q:prog 64):=match q with|Call _ name[Var Local k]=>bool_decide(name=strlit "warm_address") &&bool_decide(k=strlit "daddr") |_=>false end.
Definition Y3r q f:=negb(YyI f) ||bool_decide(f=strlit "compute_jumpdests") ||Y0p q||Yeo6 q.
Definition YOo q f:=negb(YyI f) ||Yenz q||Yeo7 q.
Example dispatch_phase_plans:site_invariant_check(fun q=>copy_leaf q||Yeo2 q)(fun q f=>outside_copy f&&Y3r q f)YaM=true/\ site_invariant_check(fun q=>false||Yeo2 q)(fun q f=>outside_copy f&&YOo q f)Yld=true.
Proof.
vm_compute;split;try reflexivity.
match goal with|-context[?d(?left= ?right)]=>destruct(d(left=right));[reflexivity|congruence]end.
Qed.
Import Qbb Qkf.
End QPL.
Module Qb3i.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau QbO Qa0 QeN Qat Qfw Qae QaT Qa8 QQ QT QJ QZ QaP Qb2 QkK Qel Qbi QaQ Qit QdB Qbl QbC Qdi Qeu Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QQ Qab QJ Qat Qae Qad.
Open Scope N_scope.
Import Qbi Qbl QbC Qdi Qa0 Qa8 QaQ Qqv Qln QBR QwM QVG QoL QcB Qkx.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:= (Y7 s bs tx msg fence first owns/\ YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h parts records zones=>if warm then YcL parts records zones packet bytes/\YBY s h parts records zones msg else YcL parts records zones packet bytes)).
Theorem Yeo8(warm:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->mapped s ->registered_by_mode warm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->registered_by_mode warm t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros OldPrefix M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Extra&IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YAq s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YC b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Away).
destruct(YcI s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(YhX s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhX s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YC b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcW t top dir parts records zones).
{ eapply(Yp7 s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(Yvv s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(Yn1 s hp dir parts records zones Dir b k Piece)as(_&_&End);apply Keep;lia. }
assert(Move:forall r,YaD s hp r ->(forall b k a,YV r b k ->YC b k a ->memory t a=memory s a) ->YaD t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaD t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Ydo s hp index b k Ready S).
destruct Ready as(Base&W&Wide&Live);pose proof(YhM s hp _ _ _ _ Live Base Wide b k S)as(_&_&End);apply Keep;lia. }
assert(ExtraT:(if warm then YcL parts records zones packet bytes/\YBY t top parts records zones msg else YcL parts records zones packet bytes)).
{ destruct warm;[destruct Extra as(Packet&Heat);split;[exact Packet|]|exact Extra].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZ4 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yma s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Ylx;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YC;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
Qed.
Theorem Yeo9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->mapped s ->YbE s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbE t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof. apply(Yeo8 false). Qed.
End Qb3i.
Module Qb3j.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw Qa8 Qat.
Import alignment.
Import QbC.
Import alignment.
Import Qb2 QaC QaK Qas QbC QzR Qab Qg8.
Local Abbreviation allocation:=(Yh0 false).
Import Qb3V QoL.
Theorem YeoA {F}(s t:state 64 F)msg hp(top:word 64)index warm:YbI s msg ->Yn s hp ->w2n msg+176<=w2n hp ->w2n hp<=w2n top ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaD s hp index ->List.Forall2(YaV s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybi s hp r) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YC msg 176 a ->memory t a=memory s a) -> (forall b k a,YV index b k ->YC b k a ->memory t a=memory s a) -> (forall r,List.In r warm ->forall b k a,YV r b k ->YC b k a ->memory t a=memory s a) ->YbI t msg.
Proof.
intros S Ptr Limit Grow Name Nt Ready Bound Live Dom Byte Msg Ix W.
refine(Yen5 s t msg hp top index index warm S Ptr Limit Name Ready(eq_trans Nt Name)_ eq_refl(or_introl eq_refl)Bound _ Live _).
- destruct Ready as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(Yf8 s t hp top _ _ _(table_lanes index)_ Old Grow Fit eq_refl Dom Byte Ix).
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Msg)|exact Bound].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Live r I)as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(Yma s t hp top _ _ _(table_lanes r)_ Old Grow Fit eq_refl Dom Byte(W r I)).
Qed.
End Qb3j.
Module Qb3k.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qay Qau Qfw QbO Qa8.
Import alignment.
Import alignment.
Import Qfr QaC Qas QbU QzR Qab Qg8.
Local Abbreviation allocation:=(Yh0 false).
Import Qb3j Qa9 QhV.
Theorem YeoB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YD bs in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbI s msg ->Yal bs tx ->w2n key+52<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n key \/w2n key+52<=w2n a ->memory t a=memory s a) ->YbI t msg.
Proof.
intros owns key((h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More) &hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable(Before&After)Early Names Dom Byte W.
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
refine(YeoA s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name ltac:(now rewrite Names)Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L E];apply W;right;lia.
- intros b k a Seg[L E];pose proof(Ydo s hp index b k Ready Seg);apply W;right;lia.
- intros r I b k a Seg[L E];apply W;destruct(proj2(proj1 Gr r(in_or_app _ _ _(or_intror I)))key 64 b k Own Seg);[right|left];lia.
Qed.
End Qb3k.
Module Qb3l.
Import Qas Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qhf QbY Qab Qau Qfw QbO Qa8 Qat.
Import alignment.
Import QbG.
Import alignment.
Import Qb2 Qfr QaC Qas QbU Qbi QzR Qaa Qab Qg8.
Local Abbreviation allocation:=(Yh0 false).
Import Qb3j.
Theorem YeoC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)lo:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbI s msg ->Yn s hp ->w2n hp<=w2n top ->lo<=w2n bs ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,lo<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory t a=memory s a) ->YbI t msg.
Proof.
intros owns(Rt&h&parts&records&zones&old&fresh&index&Ph&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)S H Grow Low IxLo Before Hi Nt Dom Byte Keep.
destruct Rt as(h0&os&fs&ws&P0&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&More).
unfold Yn in H,Ph,P0;rewrite H in Ph,P0;injection Ph as<-;injection P0 as<-.
assert(Buf:owns buf 64).
{ left;left;left;unfold YbC;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbC;right;right;right;right;right;auto. }
refine(YeoA s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L U];apply Keep;try lia;right;lia.
- intros b k a Seg[L U];pose proof(Ydo s hp index b k Ready Seg).
apply Keep;try lia;destruct(Scratch buf 64 b k(conj eq_refl eq_refl)Seg);[right|left];lia.
- intros r I b k a Seg[L U];destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as((Base&W&Wide&Live) &Avoid).
destruct(YcI s hp _ _ _ _ Live Base Wide b k Seg)as(Lb&Min&End).
pose proof(Avoid _ _ _ _ Prefix Seg)as Pos;unfold YU in Pos;change(w2n(n2w 88:word 64))with 88 in Pos.
apply Keep;try lia;destruct(Avoid _ _ _ _ Buf Seg);[right|left];lia.
Qed.
End Qb3l.
Module Qb3m.
Import Qas Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qhf Qan Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import Qhp QhG QcY QcX.
Import alignment.
Import QFq Qfr QaC Qas QbU Qg8 Qb3l.
Theorem YeoD input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbI en msg ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YbI last msg.
Proof.
intros owns D start At Nib lo L F I U P Inv Before HiBuf Stable Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkF en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YeoC en last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp lo Inv Stable Hp(N.le_refl _)L I Before HiBuf _ Dom Byte _).
- exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- intros a Low End _;exact(Old a Low End).
Qed.
End Qb3m.
Module Qb3n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ QY QbP QaW QcC Qav QDl QBI Qax Qae Qad QU Qc7 QbF QF8 Qdo Qe8.
Import panSem.
Import Qad Qax QN QU QQ QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaY Qa6 Qgb QaM Qar QvB Qan QG Qah Qaw.
Import QkC.
Import QN QJ Qcs Qaf ProtectedGlobal.
Import Qag Qaq Qav QY Qae Qad.
Import alignment.
Import Qan QhA QbP QaW Qax Qye QhQ QDl QCX QeZ Qgc QaP QaY QlW.
Import list.
Import extra.
Import QaEm QF8 QT QN QJ Qaf Qaq QhQ Qav QcC Qxq QcY QG QY QQ QU Qbb QaP Qad QGl QBI Qai QbF QyI Qgv Qye QGq QbD QWM QaH Qah QhA Qar Qae Qaw.
Import SourceSemantics.
Import Qar QY QlW.
Import Qdo Qe8 Qci Qgv QN QT QJ QG QQ QaT Qae Qad Qab QU Qh7 Qhx Qax QaX QfZ QcZ Qbc QWM Qcs Qdu QbD Qaq Qaf Qlo QaCn QhQ QbL QaEk Qc7 QaH QcY Qxq Qai.
Import Qag.
Import Base.
Import Qno QRm QbX Qct Qoq QcY Qcv Qai Qag Qav QQ QG QJ Qaf QN QT QY Qah Qaw Qae Qar Qad Qan QaWz QFK QDl.
Import panLang.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YeoE {F} mark parent(wrapper u:state 64 F)q:YqB mark parent ->excludes_site(Yip mark(Yjw mark))(fun _=>true)root_read=true ->mark root_read=false ->collect_sites(Yjw mark)root_read=[] ->code wrapper=Yi ->reached root_read wrapper q u ->mark q=true ->exists x,reached root_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygi mark _ _ D P root_read wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C Visit Here)as I.
unfold YeM in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbNX(Yjw mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YeoF {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycv6 name n seq in YqB mark seq ->YqB seqmark bind ->excludes_site(Yip mark(Yjw mark))(fun _=>true)root_read=true ->excludes_site(Yip seqmark(Yjw seqmark))(fun _=>true)root_read=true ->mark root_read=false ->seqmark root_read=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaF allocmark Qc7.writer_family)(functions guestAst)=true) ->collect_sites(Yjw mark)root_read=[] ->collect_sites(Yjw seqmark)root_read=[] ->YD7 root_read=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper call caller ->exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(YeoE mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(YeoE seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(YpP allocmark root_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YJ _ _ C _ _ Alloc)as Ce.
unfold bind,Ycv6 in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yez in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdX st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Theorem YeoG {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper YLz caller ->exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
apply(YeoF wrapper caller base YLz hash_tail(strlit "h")32 hash_site Ybpl Ybpm);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem YeoH {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper Yws caller ->exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yy.
Proof.
apply(YeoF wrapper caller base Yws decode_tail(strlit "a")56 YIr YcOC YcOD);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example only_witness_hash_sr:forallb(YaF Ybpn Ype)(functions guestAst)=true/\excludes_site Ybpn Ype root_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma YeoI {F}(en s:state 64 F)p args:code en=Yi ->reached root_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_witness_hash_sr)_ _ _ _ C(proj2 only_witness_hash_sr)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with Ybpn ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YeoJ {F}(start en:state 64 F)base addr p args initial:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->Yn en base ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->YcR root_read en(Ynp addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=Yja addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YJ _ _(proj1 M)_ _ All)as C.
pose proof(YeoI en s p args(YJ _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(YbpP _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn2 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YeoG en s base(YJ _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(Ybpr start s YLz M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybpj=Some vs)in A;cbn[Ybpj extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(YbnG entry t Yc1 Yc0 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yy6,YiA,YnO;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeoK {F}(start wrapper s:state 64 F)base p args b ls rt:code start=Yi ->reached QG.entry_call start root_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yy.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YIr p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YbpP _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(YeoH wrapper s base(YJ _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YJ _ _ C _ _ At),Fn in Lookup.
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
Theorem YeoL {F}(start wrapper s:state 64 F)base lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start root_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper Yws s ->lower<=clock s ->exists hp fp sp,YaI s hp fp sp/\ YbA hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:YZ s).
{ refine(Yli YIr start s Yws lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YpP YIr root_read wrapper s Yws(w2n base)decoder_call_allocations(YJ _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem YeoM input ctxt s0 k(en last:state 64 _)base a lower result site args initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YN site(strlit "decode_account_from_leaf")args ->YcR root_read en(Ynp a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(YeoK start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YIr site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YbpP _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Yxf _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(YeoL start en u base lower M(Yac _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(YcvJ start u t Yws args b ls rt r a out M(Yac _ _ _ D)All Here Enter(YYt input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Ynp in*;rewrite Cell;exact Prior.
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeoN f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition YeoO f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check_sr:Ye8 Yme(call_frame_check YeoN YeoO 16 16)root_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeoP:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition YeoQ f:=existsb(fun g=>bool_decide(f=g))YeoP.
Definition YeoR {F}(s:state 64 F)(a:word 64):= (forall p f args,YeoN f=true ->YN p f args ->YcR root_read s(Ynp a(memory s a))p f args) /\ (forall p st f args b ls rt,reached root_read s p st ->YN p f args ->YeoO f=true ->QJ.entry_call st f args b ls rt ->Yft b(set_locals ls(dec_clock st))a).
Lemma YEN {F}(s t:state 64 F)a rv:code s=Yi ->YeoR s a ->evaluate(root_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:Yej root_read s(Ynp a(memory s a))root_read).
{ apply(YzA root_read s(Ynp a(memory s a)) (Yx2 a(memory s a))Yme(call_frame_check YeoN YeoO 16 16));[| |exact witness_row_check_sr].
- intros q Pure u o z Site In E _;apply(Yx2 a(memory s a)u z);[|exact In].
exact(YdD _(@YhH F)q Pure u z o(YJ _ _ C _ _ Site)E).
- intros p f args Good Here;exact(Ybpt YeoN YeoO 16 root_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Lemma YeoS {F}(en s:state 64 F)p args:code en=Yi ->reached root_read en p s ->YN p(strlit "key_to_nibbles")args ->args=Ybou.
Proof.
intros C At Here;pose proof(YaU Ybov Ype(proj1 dispatch_key_arguments)root_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Ybov]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YQM)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma YeoT {F}(en s:state 64 F)site args b ls rt buf addr:code en=Yi ->reached root_read en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaG=Some(ValWord buf) ->w2n buf+64<=w2n addr ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(YeoS en s site args C At Here)as ->.
change(FLOOKUP(globals s)YQM=Some(ValWord buf))in Buf.
cbn[Ybou extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(Ybot _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key_sr:forallb(Qag.entry_ok YaG YeoQ)(functions guestAst)=true/\keeps_key YaG YeoQ root_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YE0 input ctxt s0 k en last base nib a lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YeoR en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YeoN in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(YeoJ start en base a p args(memory en a)M(Yac _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(YeoM input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yai YaG YeoQ(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as K.
apply(YeoT en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example witness_decode_keeps_cache_pointer_sr:keeps_key(strlit "ws")Ynv root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeoU input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys root_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn en base ->w2n hp<=w2n base<=w2n Yy ->Ya6 start ws ->Yb0 en hp ws item ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yn last stop/\ w2n base<=w2n stop<=w2n Yy/\ Yb0 last stop ws item/\ (forall lo hi,YGV en ws hp lo hi ->YGV last ws hp lo hi) /\ YXO start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YJ _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaG=Some(ValWord nib)).
{ rewrite(Yka input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(Yh2 root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (root_read,en)Ce witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YXO start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YEN en last addr ret Ce);[|exact Run].
exact(YE0 input ctxt s0 k en last base nib addr lower ret D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(Yz7 en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Yco9 en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qb3n.
Module Qb3o.
Import Qas Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac Qhf Qan Qcv Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbG Qg0 Qaq Qcj Qeb Qcv Qhp QhG QcY QcX.
Import alignment.
Import Qb2 Qb3i Qfr QaC Qas QbU Qb3n.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yrx)(functions guestAst) &&keeps_key key Yrx after_block_read&&keeps_key key Yrx(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkF en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YEN en last x rv C);[|exact Run].
apply(YE0 input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yh2 body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgH en).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeo8 warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yrx body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
Qed.
Theorem Y66 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)nib rv(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof. apply(account_witness_mode true after_block_read);now left. Qed.
Theorem YeoV input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intro owns;apply(Y66 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv owns).
left;left;left;unfold YbC;right;right;right;right;right;auto.
Qed.
End Qb3o.
Module QVb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QY QaW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaW QuP Qbg.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import QcY Qks Qjb QHy Qcb.
Local Transparent Yi.
Import Qno Qd1.
Theorem Ykt input ctxt s0 k init en p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas init ->reached Yas init p en ->FLOOKUP(globals en)YaG=FLOOKUP(globals(YcJ start))YaG.
Proof.
intros D start Init At.
assert(C:code start=Yi)by(change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)).
destruct output_workspace_checks as(_&_&_&Closed&Root&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad Init)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Reach)Stable(reached_trans _ _ _ _ _ _ Sub At))).
exact(Y5L input ctxt s0 k st D Reach).
Qed.
End QVb.
Module Qb3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QJ Qaf QY QqP QgF Qbg QaW Qbv QaH Qfv Qj5 QcF Qkf Qfr Qg8 QaC QbU Qas Qaa QbG Qhj QcB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3m Qb3o QcX Qai Qhp QhG QcY Qan QVb QxO Qd3 Qax8 QfO QEQ Qbn.
Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ybd start pl ->exists nib,FLOOKUP(globals en)YaG=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(YFA input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Ykt input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma Y4Y {F}(en z:state 64 F)r:code en=Yi ->evaluate(after_block_read,en)=(r,z) ->YaZ r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag v|]|];try contradiction.
- now exists v.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yj1(after_block_read,en)C ltac:(vm_compute;reflexivity)_ _ E v eq_refl).
- change(evaluate(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),en)=(None,z))in E.
destruct(YBz _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&b&ls&rt&val&mid&last&_&_&_&_&_&_&Tail&_).
exfalso;exact(YeI0 _ _ _ Tail).
Qed.
Theorem YeoW input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in(forall b len,Yaj base packet stop b len ->owns b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(r,z) ->YaZ r ->lower<=clock z ->scan en ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory en a.
Proof.
intros base scan Sub D start At Nib NB SB Pbs Bbo Bar Floor Before Buf Pl Bo U P Run Flow Cut(Gr&Ix).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
destruct(Y4Y en z r C Run Flow)as[v ->].
split;[split|].
- refine(Y66 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns _ D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P Gr Run Cut).
apply Sub;left;left;left;unfold YbC;right;right;right;right;right;auto.
- refine(YeoD input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P _ Before Buf Ix Run Cut).
exact(conj(Yd3 en bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- destruct(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&End&Top&_).
intros a A;assert(Bounds:w2n pl<=w2n a/\w2n a+8<=w2n h).
{ destruct A as[L|[Lo Hi]];[|lia];destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
apply(YkF en z a v C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en z h nib a lower v D At Ptr Max ltac:(lia)Nib);try assumption;lia.
Qed.
Theorem YeoX input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yaj(fun b len=>base b len \/(b=bo/\len=Ydl bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(r,z) ->YaZ r ->lower<=clock z ->scan en ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory en a.
Proof.
intros base owns scan.
apply(YeoW input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r owns).
intros b len[I|I];[left;now left|now right].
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
Import QbD Qdu Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QSR QfZ Qbc QcZ QN QT QaV Qbn QaU QcF.
Local Opaque evaluate Yi guestAst.
Fixpoint phrase_tree_check(phrase:prog 64->bool)(leaf:funname->bool)(fuel:nat)f:bool:=if leaf f then true else if arithmetic_reader 8 f then true else match fuel with|O=>false|S n=>match FLOOKUP Yi f with|Some(_,(body,_))=>Ye8(fun q=>phrase q||Yme q) (phrase_tree_check phrase leaf n)body|None=>false end end.
Theorem YeoY {F} root(start:state 64 F)(P:state 64 F->Prop)lower phrase leaf:mapped start -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall q u r z,phrase q=true ->reached root start q u ->evaluate(q,u)=(r,z) ->YaZ r ->lower<=clock z ->P u ->P z) -> (forall q f xs u b ls rt r z,leaf f=true ->reached root start q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z) ->forall fuel q f xs u b ls rt r z,phrase_tree_check phrase leaf fuel f=true ->reached root start q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z.
Proof.
intros M Same Atom Terminal;induction fuel as[|n IH];intros q f xs u b ls rt r z Pass At Here Enter call Eval Flow Cut Live;cbn[phrase_tree_check]in Pass;destruct(leaf f)eqn:Base in Pass;try solve[exact(Terminal _ _ _ _ _ _ _ _ _ Base At Here Enter Eval Flow Cut Live)].
all:pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
all:destruct(arithmetic_reader 8 f)eqn:Read in Pass;try solve[destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(Yb3 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live)].
- discriminate Pass.
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YbD root start q u f xs p ls rt At Here Enter)as Root;fold call in Root.
assert(Plan:Yej p call P p).
{ refine(Y1X p call P _(phrase_tree_check phrase leaf n)p Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test(reached_trans _ _ _ _ _ _ Root V)Run Out ltac:(lia)Old). }
pose proof(path_mapped p call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(YdD no_reads YhH a Good s t o(proj1 Ms)Run)D B Old).
- intros a name args Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbD p call a s name args body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(IH _ _ _ _ _ _ _ _ _ Good(reached_trans _ _ _ _ _ _ Root V)H En Run Out ltac:(lia) (Same s entry(path_mapped p call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
Definition YeoZ:=phrase_tree_check(fun _=>false).
Definition Yeoa {F} root(start:state 64 F)P lower leaf M Same:=YeoY root start P lower(fun _=>false)leaf M Same(fun q u r z Bad=>ltac:(discriminate)).
End Qb3q.
Module Qb3r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu QaYU QTG Qcq Qay QDn QaK Qg7 Qau QbC Qa8 QcN Q8z QtD Qlc Qcy Qfk Qg2 Qbl QTC Qbh Qeh Q7s QhV Qbb.
Lemma Yeob {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaR s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->YdV s t(w2n(YD bs))52 ->Yao t base(record_offset spec)(Yq item) /\YaR t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Lo Roof Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof(Y6H s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaV s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybq s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya9 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|]];unfold base;destruct blk;rewrite Yo by(pose proof(w2n_lt hp);lia);[left|right];lia.
- apply(Yrw t hp stop q Grow);apply(YeU s t hp q R Dom Byte).
intros b len a Seg[L Top];pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Sep.
unfold YU in Sep;apply Keep;lia.
Qed.
Theorem Yeoc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygb s tx(YD bs) ->Yb2 s bs tx ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->YdV s t(w2n(YD bs))52 ->Ygb t tx(YD bs) /\Yb2 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Lo Roof Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yeob s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Lo Roof Keep)as(Cs&Cr).
destruct(Yeob s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Lo Roof Keep)as(As&Ar).
destruct(Yeob s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Lo Roof Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3r.
Module Qb3s.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qcq QDn QbG QaK Qg7 Qau QbC Qa8 QcN Q8z QtD Qcy Qg2 Qbl QTC Qbh QcP.
Lemma Yeod {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp q r spec:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec tx_rows ->Yao s tx(record_offset spec)(Yq q) ->YaR s hp q ->Yao s bs 72(Yq r) ->YaR s hp r ->Yav(YV q)r/\w2n bs+80<=w2n(Yq r).
Proof.
intros(h&old&fresh&H&Al&Lim&BsLo&TxLo&BG&TG&Block&Tx&ND&Group&Bounds)Ptr In Sq Rq Sr Rr.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Mem)as(pre&ab&post&Eo&Sb&_).
destruct(Ybq s tx _ fresh spec Tx In)as(pr&aq&ps&Ef&Sa&_).
assert(Ib:List.In ab(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Iq:List.In aq fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In aq(old++fresh))by(apply in_or_app;auto).
pose proof(Y6H s hp _ _ Group)as Gr.
destruct(proj1 Gr ab Ib)as(Rb&Away).
assert(Eb:r=ab)by(apply(Ya9 s hp hp r ab(proj1 Rr)Rb);pose proof(proj2 Sr);pose proof(proj2 Sb);change(record_offset YaJ)with 72 in*;congruence).
assert(Ea:q=aq)by(apply(Ya9 s hp hp q aq(proj1 Rq)(proj1(proj1 Gr aq Ia)));pose proof(proj2 Sq);pose proof(proj2 Sa);congruence).
subst r q;split.
- apply(proj2 Gr ab aq Ib Ia);intro Same.
assert(Cut:old++fresh=pre++ab::(post++fresh))by(rewrite Eo,<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq ab)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(O:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[L|L];change(w2n(n2w 88:word 64))with 88 in*;destruct Rb as(Base&_);unfold sourceBase in Base;lia.
Qed.
End Qb3s.
Module Qb3t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau Qa8 QcN Qlc QtM Qad7 QrE.
Theorem Yeoe {F}(s t:state 64 F)owner hp item off name key:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yao s owner off(Yq item) ->YaR s hp item ->w2n key+Yau item+7<=w2n(Yq item) ->Ya s(strlit name)key ->evaluate(Yec off name,s)=(None,t) ->exists stop out,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq out=Yq item/\Yau out=Yau item/\YaR t stop out.
Proof.
intros M H Al Lim Ts Slot Row Older Key Run.
destruct(Yl4 s t _ name owner(Yq item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
pose proof(YiL s en hp item Entry Row)as Re.
destruct(YpX en fin hp rv Me He Al Lim Body)as(_&stop&P&A&Span).
assert(Pt:Yn t stop)by(change(Yn(Yj t)stop);rewrite Exit;exact P).
destruct(YdBQ en fin hp item key _ rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Hp&_&Grown)].
- exists stop,item;split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(Yrw t hp stop item(proj1 Span)(YiL fin t hp item Exit Same)).
- unfold Yn in Hp;rewrite P in Hp;injection Hp as<-.
exists stop,(relocated_row item hp ns ord);split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(YiL fin t stop _ Exit Grown).
Qed.
End Qb3t.
Module Qb3u.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qcq Qay QDn QbG Qg7 Qau Qbi Qa8 QcN Q8z QtD Qlc QrE Qfk Qg2 QTC QsM Qbh QcP Qb3s QvQ Qeh Qad7 QtM Q7s.
Theorem Yeof {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->Ygb s tx(YD bs) ->Yb2 s bs tx ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder/\Ygb t tx(YD bs) /\Yb2 t bs tx.
Proof.
intros M G(hc&c&Hc&Sc&Rc&Wc&Floor) ((ha&a&Ha&Sa&Ra&Wa) &hp&r&H&Sr&R&Width)Low High Addr Run.
pose proof G as(h&old&fresh&Pg&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yn in Pg,Hc,Ha;rewrite H in Pg,Hc,Ha;injection Pg as<-;injection Hc as<-;injection Ha as<-.
destruct(Yeod s bs pl rows n bo arr tx log builder hp a r(Build_record_table 8 20 24 32)G H(or_introl eq_refl)Sa Ra Sr R)as(AwayA&Base).
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Yeod s bs pl rows n bo arr tx log builder hp c r _ G H Cin Sc Rc Sr R)as(AwayC&_).
destruct(Yd3m s t bs pl rows n bo arr tx log builder addr ret M G Low High Addr Run)as(Gt&Outer).
destruct(YpV s t bs(Yq r)ret(proj1 M)BG Sr Run)as(en&fin&rv&key&Entry&Exit&Key&T&K&V&Body).
unfold Ya in Key,Addr;rewrite Addr in Key;injection Key as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
pose proof(YiL s en hp r Entry R)as Re.
destruct(YpX en fin hp rv Me He Al Lim Body)as(_&stop&Pf&As&Span).
assert(Pt:Yn t stop)by(change(Yn(Yj t)stop);rewrite Exit;exact Pf).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yla en fin hp r addr(n2w 1)rv(proj1 Re)He Lim Me T K V Body)as Keep.
assert(Peer:forall q,YaR s hp q ->Yav(YV q)r ->YaR t stop q).
{ intros q Rq Away;apply(Yrw t hp stop q(proj1 Span));apply(YeU s t hp q Rq Dom Byte).
intros b len cell Seg Word;pose proof Rq as((BaseQ&W&Str&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep BaseQ Str b len Seg)as(L&Nn&End).
change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;exact(Keep b len cell L Nn End(proj1(YfK _ _)Away b len Seg)Word). }
assert(TxSlot:forall off tab,off+8<=72 ->Yao s tx off tab ->Yao t tx off tab).
{ intros off tab Off(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite(Outer tx 72 _(or_intror(conj eq_refl eq_refl)));[exact Cell|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
split;[exact Gt|split].
- exists stop,c;split;[exact Pt|split;[exact(TxSlot 40 _ ltac:(lia)Sc)|exact(conj(Peer c Rc AwayC)(conj Wc Floor))]].
- split;[exists stop,a;exact(conj Pt(conj(TxSlot 8 _ ltac:(lia)Sa)(conj(Peer a Ra AwayA)Wa)))|].
assert(Bslot:Yao t bs 72(Yq r)).
{ destruct Sr as(D&Cell);split;[now rewrite Dom|].
assert(O:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
unfold Yl in*;rewrite(Outer _ _ _ O);[exact Cell|unfold YC;change(w2n(n2w 88:word 64))with 88;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Older:w2n addr+Yau r+7<=w2n(Yq r))by(rewrite Width;lia).
destruct(YdBQ en fin hp r addr(Word(n2w 1))rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Pe&_&Grow)].
+exists stop,r;exact(conj Pt(conj Bslot(conj(Yrw t hp stop r(proj1 Span)(YiL fin t hp r Exit Same))Width))).
+unfold Yn in Pe;rewrite Pf in Pe;injection Pe as<-;exists stop,(relocated_row r hp ns ord);exact(conj Pt(conj Bslot(conj(YiL fin t stop _ Exit Grow)Width))).
Qed.
End Qb3u.
Module Qb3v.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qcq Qay QDn QbG QaK Qg7 Qau QbC Qbi Qa8 QcN Q8z QtD Qlc Qcy Qfk Qg2 Qbl QTC Qbh QcP Qeh Q7s.
Lemma Yeog {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaR s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yao t base(record_offset spec)(Yq item) /\YaR t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof(Y6H s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaV s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybq s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya9 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrw t hp stop q Grow);apply(YeU s t hp q R Dom Byte).
assert(O:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
intros b len a Seg[L Top];pose proof Ready as(Base&W&Str&Contents).
destruct(YcI s hp _ _ _ _ Contents Base Str b len Seg)as(First&Width&End).
destruct(Apart _ _ _ _ O Seg)as[Hi|Hi];change(w2n(n2w 88:word 64))with 88 in Hi;apply Keep;lia.
Qed.
Theorem Yeoh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygb s tx(YD bs) ->Yb2 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ygb t tx(YD bs) /\Yb2 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yeog s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Yeog s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Yeog s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3v.
Module Qb3w.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qhf Qan Qcv QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import Qcq Qcv Qhp QhG QcX QlU.
Import alignment.
Import Qb3v QtD Qeh.
Theorem Yeoi input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 en bs pl rows n bo arr tx log builder ->Ygb en tx(YD bs) ->Yb2 en bs tx ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ygb last tx(YD bs) /\Yb2 last bs tx.
Proof.
intros D start Sys Site U P G Cache Indexes Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(YcvV input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkF en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Yeoh en last bs pl rows n bo arr tx log builder hp next G Hp H(proj1 Span)Cache Indexes Dom Byte Old).
Qed.
End Qb3w.
Module Qb3x.
Import QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import Qcq QcX.
Import alignment.
Import QJY Qj9 Qb3u Qb3w QtD Qeh Qxx.
Definition Yeoj {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=Ya3 s bs pl rows n bo arr tx log builder/\Ygb s tx(YD bs) /\Yb2 s bs tx.
Lemma Yeok {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Yj t=Yj s ->Yeoj s bs pl rows n bo arr tx log builder ->Yeoj t bs pl rows n bo arr tx log builder.
Proof.
intros E(G&Cache&Ix);split;[change(Ya3(Yj t)bs pl rows n bo arr tx log builder);now rewrite E|exact(conj(YjJ s t _ _ E Cache)(Yd1 s t _ _ E Ix))].
Qed.
Theorem Yeol input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yeoj st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yeoj last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqm _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exact(Yeok st last bs pl rows n bo arr tx log builder Eq G).
- destruct(Yeok st en bs pl rows n bo arr tx log builder Entry G)as(MarkG&Cache&Ix).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yeof en fin bs pl rows n bo arr tx log builder target v Me MarkG Cache Ix Low High Key Mark)as Fin.
destruct(Yeok fin before bs pl rows n bo arr tx log builder Next Fin)as(Gw&Cw&Iw).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd6D input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
pose proof(Yeoi input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Cw Iw Floor Read ltac:(lia))as Both.
exact(Yeok done_ last bs pl rows n bo arr tx log builder Exit(conj Gt Both)).
Qed.
End Qb3x.
Module Qb3y.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qay QDn QbG QaK Qg7 Qau QbC Qbi Qa8 QcN Q8z QtD Qlc Qcy Qfk Qg2 Qbl QTC QsM Qbh QcP Qb3s Q7s Qb3t Qb3x Qabu.
Theorem Yeom {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Yeoj s bs pl rows n bo arr tx log builder ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 40 "k",s)=(None,t) ->Yeoj t bs pl rows n bo arr tx log builder.
Proof.
intros M(G& (hc&c&Hc&Sc&Rc&Wc&Floor) & (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Key Run.
pose proof G as(hp&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
set(buf:=YD bs)in*.
assert(Fit:w2n buf+64<=dimword 64).
{ pose proof(proj1 Rc)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((Off&Nn&Or) &_&_&_) &_).
change(w2n buf+64<=18446744073709551616);change(w2n hp<=2952790016)in Lim;lia. }
destruct(Yd6M s t bs pl rows n bo arr tx log builder M G Fit Key Run)as(Gt&Outer).
destruct(Yeoe s t tx hp c 40 "k" buf M H Al Lim TG Sc Rc ltac:(rewrite Wc;lia)Key Run)as(stop&out&P&Al0&Grow&Same&Size&Ro).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
assert(Record:forall base len off tab,YdF(YbC bs pl rows n log bo arr builder tx)tx base len ->off+8<=len ->Yao s base off tab ->Yao t base off tab).
{ intros base len off tab O Off(D&V);split;[now rewrite Dom|unfold Yl in*;rewrite(Outer base len _ O);[exact V|unfold YC;destruct(Bounds _ _ O)as(_&_&Top);rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
assert(TxO:YdF(YbC bs pl rows n log bo arr builder tx)tx tx 72)by(right;auto).
assert(BO:YdF(YbC bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
destruct(Yl4 s t 40 "k" tx(Yq c)buf(proj1 M)TG Sc Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
pose proof(Yla en fin hp c buf(n2w 1)rv(proj1(YiL s en hp c Entry Rc))He Lim Me T K V Body)as Keep.
pose proof(Y6H s hp _ _ Group)as Gr.
assert(Member:forall base specs items spec q,(forall x,List.In x items ->List.In x(old++fresh)) ->List.Forall2(YaV s base)specs items ->List.In spec specs ->Yao s base(record_offset spec)(Yq q) ->YaR s hp q ->List.In q(old++fresh)).
{ intros base specs items spec q Side Re In Slot R.
destruct(Ybq s base specs items spec Re In)as(pr&actual&po&E&S0&_).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite E;apply in_elt).
assert(Eq:q=actual)by(apply(Ya9 s hp hp q actual(proj1 R)(proj1(proj1 Gr actual I)));pose proof(proj2 Slot);pose proof(proj2 S0);congruence).
now rewrite Eq. }
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
assert(L:forall q,List.In q old ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
assert(Ri:forall q,List.In q fresh ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
pose proof(Member tx tx_rows fresh _ c Ri Tx Cin Sc Rc)as Ic.
assert(Peer:forall q,List.In q(old++fresh) ->YaR s hp q ->Yau q=20 ->YaR t stop q).
{ intros q Iq Rq Width;assert(Ne:Yq c<>Yq q)by(intro Eq;pose proof(Ya9 s hp hp c q(proj1 Rc)(proj1 Rq)Eq)as ->;lia).
apply(Yrw t hp stop q(proj1 Grow));apply(YeU s t hp q Rq Dom Endian);intros base len cell Seg Cont.
pose proof Rq as((B&W&Str&Rep) &_);destruct(YcI s hp _ _ _ _ Rep B Str base len Seg)as(Low&Bytes&End).
change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;exact(Keep base len cell Low Bytes End(proj1(YfK _ _)(proj2 Gr c q Ic Iq Ne)base len Seg)Cont). }
split;[exact Gt|split].
- exists stop,out;split;[exact P|rewrite Same;split;[exact(Record tx 72 40 _ TxO ltac:(lia)Sc)|exact(conj Ro(conj(eq_trans Size Wc)Floor))]].
- split.
+exists stop,a;exact(conj P(conj(Record tx 72 8 _ TxO ltac:(lia)Sa)(conj(Peer a(Member tx tx_rows fresh(Build_record_table 8 20 24 32)a Ri Tx(or_introl eq_refl)Sa Ra)Ra Wa)Wa))).
+exists stop,b;exact(conj P(conj(Record bs 80 72 _ BO ltac:(lia)Sb)(conj(Peer b(Member bs _ old _ b L Block Bin Sb Rb)Rb Wb)Wb))).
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
Import QN QT QJ QQ QeF QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Q9V QhX QhV Qcq Qay.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya3 s bs pl rows n bo arr tx log builder ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ya3 t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd3P s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qb3r Qb3y Qb3x Qeh QtD Qxx.
Lemma Yeon {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Yeoj s bs pl rows n bo arr tx log builder ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yeoj t bs pl rows n bo arr tx log builder.
Proof.
intros(G&C&I)Data Dom Byte;pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
exact(conj(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)(conj(Yxa s t _ _ C Gl Dom Byte Mem)(YFF s t _ _ I Gl Dom Byte Mem))).
Qed.
Theorem Yeoo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YD bs in mapped s ->Yeoj s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yeoj t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Ready Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(Yeon s t bs pl rows n bo arr tx log builder Ready Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yeon s en bs pl rows n bo arr tx log builder Ready Before De Be)as Ren.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRb entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);destruct(Yeok en entry bs pl rows n bo arr tx log builder eq_refl Ren)as(Ge0&Ce&Ie);pose proof Ge0 as(hp&_&_&H&_);assert(Hz:Yn z hp)by(unfold Yn;rewrite Gz;exact H);pose proof(Yeoc entry z bs pl rows n bo arr tx log builder hp hp Ge0 H Hz(N.le_refl _)Ce Ie(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Lo Floor Around)as Both;pose proof(Y67 entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(Yeom u mid bs pl rows n bo arr tx log builder Mu(Yeok z u bs pl rows n bo arr tx log builder eq_refl(conj Gz0 Both))Key Write)as Gm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yeon mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qb3z.
Module Qb40.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qdj Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QxE QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qdj Qau Qa8 QcN Q8z QtD QSt Qlc Qbh QTC Qg2 Qgm QHg QxE QaoI.
Theorem Yeop {F}(s t:state 64 F)owner hp tab stop row name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->sourceBase<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp<=w2n Yy ->record_offset row+8<=72 ->YP2 row ->YBP s owner tab stop row ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->globals t=globals s/\exists item,Yao t owner(record_offset row)(Yq item) /\ Yq item=tab/\Yau item=record_key_size row/\YaR t hp item.
Proof.
intros M Ts H Base Gap Lim Off Compat Stored Key Run.
destruct(ProofBatch0049.QxE.Ycan s t owner hp tab stop row name key M Ts H ltac:(unfold sourceBase in Base;lia)Gap Lim Off Stored Key Run)as(G&SlotT&_).
destruct Stored as(Slot&Span&Empty).
destruct(Yclj s tab stop row ltac:(lia)Compat Empty)as(item&Addr&Size&Str&Before).
destruct(Yl4 s t _ name owner tab key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(R:Ybi en stop item).
{ change(YaD(Yj s)stop item)in Before;rewrite<-Entry in Before;destruct Before as(B&W&Wide&C);split;[exact B|split;[exact W|split;[exact Wide|now apply YKU]]]. }
assert(Root:Yep en(Yq item)).
{ rewrite Addr;change(Yep(Yj en)tab);rewrite Entry;destruct Empty as(ks&ns&ord&half&_&_&Root&_);exact Root. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
rewrite<-Addr in T.
destruct(Yd4h en fin stop item _ rv R Root Me T V Body)as(_&Row).
split;[exact G|exists item;split;[now rewrite Addr|split;[exact Addr|split;[exact Size|]]]].
apply(Yrw t stop hp item(proj1 Lim));exact(YiL fin t stop item Exit Row).
Qed.
End Qb40.
Module Qb41.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy Qg4 QaX QG Qae Qad.
Import SourceSemantics.
Import Qac QeK QaT QG Qee.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf QbY Qgt Qay QtD Qeh QjO Qee Qab QeF QaT Qb40 QaYf QeK QcP Qa0 QaoI.
Theorem Yeoq {F}(start sys mid mark after:state 64 F)target lower bs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->sourceBase<=w2n bs ->YsG sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->exists tx,FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\Ygb after tx(YD bs) /\Yb2 after bs tx.
Proof.
intros M B At U S Time Base Init(h&Ph&Floor)New E Key Mark.
destruct(Ytx start sys mid lower M B At U S Time New)as(tx&Ptr&Ts&Gbs&Dmid&_&Older).
change(Yn sys h)in Ph;unfold Yn in Ph;rewrite Ptr in Ph;injection Ph as<-.
pose proof(proj1(proj2 Init))as LowKey.
destruct(YPI start sys mid M B At New)as(owner&hp&_&Step&To&Hp&Al&Lim&Rows).
rewrite Ts in To;injection To as<-.
assert(MarkM:mapped mark)by(change(mapped(Yj mark));rewrite E;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M At))).
assert(Tm:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord tx));rewrite E;exact Ts).
assert(Hm:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
change(records_in_order(Yj mid)tx(Yab tx(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&stop&Start&Stored&Bound&More).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Yeop mark after tx hp src stop row "addr" target MarkM Tm Hm ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(8+8<=72);lia) (QcP.tx_row_compatible row In)Stored Key Mark)as(Gl&item&Slot&Addr&Width&R).
assert(Ha:Yn after hp)by(unfold Yn;rewrite Gl;exact Hm).
assert(Ta:FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))by(now rewrite Gl).
destruct(Ycve start sys mid mark after target M B At New E Key Mark)as(o&top&src2&end2&_&_&Before&Span&_&T2&H2&_&_&Later).
rewrite Ta in T2;injection T2 as<-;unfold Yn in H2;rewrite Ha in H2;injection H2 as<-.
set(codeRow:=Build_record_table 40 52 56 8).
assert(Member:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow Member ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(One:records_in_order after tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Code|split|apply N.le_refl]).
destruct(Ydsw after tx ct ce hp[codeRow]codeRow ltac:(lia)End(QcP.tx_row_compatible _(or_intror Member)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
assert(Ib:YsG mid bs)by(apply(Yclg sys mid bs Init Dmid);intros a Lo Fit;apply Older;[unfold sourceBase in Base;lia|lia]).
change(YsG(Yj mid)bs)in Ib;rewrite<-E in Ib.
destruct(Ycvg start sys mid mark after target tx M B At New E Key Mark Ts ltac:(unfold sourceBase in Base;lia))as(_&D&_&Keep).
assert(Ia:YsG after bs)by(apply(Yclg mark after bs Ib D);intros a Lo Fit;apply Keep;[unfold sourceBase in Base;lia|lia]).
exists tx;split;[exact Ta|split].
- exists hp,c;split;[exact Ha|split;[exact Sc|split;[exact Rc|split;[exact Wc|lia]]]].
- split;[exists hp,item;exact(conj Ha(conj Slot(conj R Width)))|apply(Ydsx after bs hp);[pose proof(proj1 Init);lia|lia|exact Ha|exact Ia]].
Qed.
End Qb41.
Module Qb42.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy Qg4 QaX QG Qae.
Import SourceSemantics.
Import QeK QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qhf QbY Qgt Qay QTC QtD Qeh Qab QeF QaT QaYf QeK QcP Qa0 QaoI Qd4 Qhr Qau Qat Qb41 Qb3t Qcq QMM QaRI Qa8 Qao.
Theorem Yeor {F}(start sys mid mark after second t:state 64 F)target lower bs pl rows n bo arr tx log builder:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->sourceBase<=w2n bs ->YsG sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya3 second bs pl rows n bo arr tx log builder ->96<=w2n target ->w2n target+24<=w2n bs ->Ya second(strlit "addr")target ->evaluate(Yec 8 "addr",second)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\Ygb t tx(YD bs) /\Yb2 t bs tx.
Proof.
intros M Base At U S Time Low Init Floor New E Key Mark Frame G L Fit Addr Run.
destruct(Yeoq start sys mid mark after target lower bs M Base At U S Time Low Init Floor New E Key Mark)as(o&To&_&Acc&_).
destruct(Ycve start sys mid mark after target M Base At New E Key Mark)as(owner&hp&src&edge&Ma&_&Before&Span&Limit&Ts&H&Slot&Live&Later).
pose proof G as(h&_&_&Hg&Al&_&Bg&Tg&_&Tx&_).
change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord tx))in Tx;rewrite Frame in Tx;change(FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in Ts,To;injection Ts as<-;injection To as<-.
change(Yn(Yj second)h)in Hg;rewrite Frame in Hg;change(Yn after h)in Hg;unfold Yn in Hg;rewrite H in Hg;injection Hg as<-.
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Ma).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord tx));rewrite Frame;exact Tx).
assert(Hs:Yn second hp)by(change(Yn(Yj second)hp);rewrite Frame;exact H).
destruct(Y43 after second tx Frame Acc)as(h&item&Ptr&Si&Row&Width);unfold Yn in Ptr;rewrite Hs in Ptr;injection Ptr as<-.
assert(Src:Yao second tx 8 src)by(change(Yao(Yj second)tx 8 src);rewrite Frame;exact Slot).
assert(Ai:Yq item=src)by(pose proof(proj2 Si)as X;pose proof(proj2 Src)as Y;congruence).
destruct(Yeoe second t tx hp item 8 "addr" target Ms Hs Al Limit Ts2 Si Row ltac:(rewrite Ai,Width;lia)Addr Run)as(stop&out&P&_&Grow&Aout&Wout&R).
destruct(Yd66 second t bs pl rows n bo arr tx log builder target Ms G L ltac:(lia)Addr Run)as(Gt&Keep).
assert(Sout:Yao t tx 8(Yq out)).
{ rewrite Aout;destruct Si as(D&V);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|unfold Yl in*;rewrite(Keep tx 72 _(or_intror(conj eq_refl eq_refl)));[exact V|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
set(codeRow:=Build_record_table 40 52 56 8).
assert(In:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow In ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(Cs:YBP second tx ct ce codeRow)by(change(YBP(Yj second)tx ct ce codeRow);rewrite Frame;exact Code).
assert(Ls:YIB second edge src 20 24)by(change(YIB(Yj second)edge src 20 24);rewrite Frame;exact Live).
pose proof(Ycam second t tx hp src edge ct ce 20 24 codeRow "addr" target Ms Ts2 Hs ltac:(unfold sourceBase in Low;lia)Before Gap ltac:(lia)ltac:(cbv[codeRow record_offset];lia)Src Ls ltac:(unfold Ylj;lia)Span Cs Addr Run)as Ct.
assert(One:records_in_order t tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Ct|split|apply N.le_refl]).
destruct(Ydsw t tx ct ce stop[codeRow]codeRow ltac:(lia)ltac:(lia) (QcP.tx_row_compatible _(or_intror In)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
destruct(Ycvh start sys mid mark after second t target lower tx hp M Base At New E Key Mark Frame Addr Run Ts2 Hs U S Time)as(H0&Old).
destruct Floor as(h&Ph&Bound);unfold Yn in H0;rewrite Ph in H0;injection H0 as ->.
destruct(Old ltac:(unfold sourceBase in Low;lia))as(_&Dom&_&Mem).
assert(It:YsG t bs)by(apply(Yclg sys t bs Init Dom);intros a Lo BoundA;apply Mem;[unfold sourceBase in Low;lia|lia]).
assert(Co:w2n(YD bs)+59<=w2n(Yq c))by lia.
split;[exact Gt|split;[exists stop,c;exact(conj P(conj Sc(conj Rc(conj Wc Co))))|split]].
- exists stop,out;exact(conj P(conj Sout(conj R(eq_trans Wout Width)))).
- apply(Ydsx t bs stop);[pose proof(proj1 Init);lia|lia|exact P|exact It].
Qed.
End Qb42.
Module Qb43.
Import Qay QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qhf QbY Qab Qay Qgt Qau Qfw Qa0 Qa8.
Import alignment.
Import QbG Qcq QbL QMM QpK QsJ QsR Qbk Qy0 QxE QAz QcX QaiR Qb42 Qeh QtD.
Theorem Yeos input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGT sys bs pl rows n bo arr ->YsG sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya3 st bs pl rows n bo arr tx log builder/\Ygb st tx(YD bs) /\Yb2 st bs tx/\exists result,Yj result=Yj last/\Yd68 sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial Floor;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd69 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M(Yac _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YcuQ _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(Gs:Ya3 second bs pl rows n bo arr tx log builder)by(change(Ya3(Yj second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd66 second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st target=memory sys target)by(exact(YdZM start sys mid mark after second st target lower tx h M(Yac _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeor start sys mid mark after second st target lower bs pl rows n bo arr tx log builder M(Yac _ _ _ D)Fsite U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Base Initial Floor Fresh Frame Addr Mark Entry Gs Low High SecondAddr Second)as(_&Cache&Indexes).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(conj Cache(conj Indexes(ex_intro _ result(conj Final Cont)))))))))))).
Qed.
End Qb43.
Module Qb44.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qan Qgr Qag QbY Qab Qay Qgt Qau Qcg Qfw Qa8.
Import alignment.
Import QbG Qcq QbL QsJ QsR Qy0 QhX QBo QaiT QIk Qcg Qb3x Qb3v Qb43.
Theorem Yeot input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGT sys bs pl rows n bo arr ->YsG sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Yeoj lookup bs pl rows n bo arr tx log builder/\Yd67 sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor BlockOrder.
destruct(Yeos input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor)as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&Cache&Ix&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yeol input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P(conj G(conj Cache Ix))Floor Addr Low ltac:(lia)Read End)as After.
destruct(Yeok last result bs pl rows n bo arr tx log builder Final After)as(Gr&Cr&Ir).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(Y0e start lookup next M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:Ya3 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd3P result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(Ym4 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YdZQ lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yj result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(YdZO input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
pose proof(Yeoh result lookup bs pl rows n bo arr tx log builder hp next Gr Ptr Hn(proj1 Span)Cr Ir Dom Byte(fun a _=>Keep a))as Both.
exact(conj(conj Gl Both)Done).
Qed.
End Qb44.
Module Qb45.
Import QaC QEH Qbs Qay QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbx Qgy Qg4 QbH QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qac Qhf Qan Qbx QbY QdW Qab Qay Qgt Qau Qcg Qfw Qa8.
Import alignment.
Import QbG Qcq QbL QsJ QsR QR6 QLQ QQi QQ5 Qcg QdV Qa9 QahV QaiV QdW QjY Qb3z Qb44 Qb3x Qb3v QtD Qeh QaK Qbu.
Definition Yeou {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:= (Yam s bs pl rows n bo arr tx log builder msg fence first/\ Ygb s tx(YD bs) /\Yb2 s bs tx) /\ (w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160)).
Theorem Yeov input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGT sys bs pl rows n bo arr ->YsG sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yl wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys YhS wrapper/\ evaluate(YhS,wrapper)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yal bs tx/\w2n YG<=w2n bs) /\Ya3 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Yc8 wrapper bs pl rows n bo arr tx log builder msg fence first/\Yeou wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(Yeot input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ym4 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof(proj1 Group)as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yeoo lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
destruct(Yeok codefin ready bs pl rows n bo arr tx log builder Frame Fin)as(Gr&Cr&Ir).
destruct(Yd6H YHt Yl5 YhS ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdH _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y3v sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6L start wrapper next M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(Ycxw input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YIS _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YIS _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
destruct(YdXe _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(Yctp sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdZS start wrapper msg target lower M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yj ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y7Q ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(Ycy1 ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
split;[exact Active|split;[split;[exact(Ycy2 wrapper bs pl rows n bo arr tx log builder msg hp first Active)|]|]].
- apply(Yeoh ready wrapper bs pl rows n bo arr tx log builder hp next Gr Ptr Hn ltac:(lia)Cr Ir Dom Byte);intros a _ Fit;exact(Keep a Fit).
- pose proof(proj2 P1)as FirstSlot;pose proof(proj2 P2)as OtherSlot.
unfold Y8,Yl in*;rewrite FirstSlot,OtherSlot;cbn;lia.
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
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import QasO Qeg Qgv Qhx QaH Qbs Qao Qbb Qgb.
Import Qjq Qda QaS Qfx Qbr ProtectedGlobal.
Definition Yeow:=YqW YNk(strlit "acct_new").
Lemma Yeox:arena_check Yeow(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Y3t {F} low:@Y7D(YaK low)F(Yh guestFn_acct_empty).
Proof.
refine(Ypr _(YsV low)_ _ _ Yeox).
exact(@YDq(YaK low)(YsV low)F YNk(strlit "acct_new")(YbJi low)).
Qed.
Lemma Y3s {F}:@Y7D YzP F(Yh guestFn_acct_empty).
Proof.
refine(Ypr _ Y6W _ _ _ Yeox).
exact(@YDq YzP Y6W F YNk(strlit "acct_new")Ybkf).
Qed.
End Qb46.
Module Qb47.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbD Qdu Qaj Qac QQ QG QJ Qaq.
Open Scope N_scope.
Import QSR Qbc QcZ QN QT QaV Qbn QaU QcF.
Local Opaque evaluate Yi guestAst.
Import Qb3q.
Theorem Yeoy {F}(x z:state 64 F)f args b ls rt r(P:state 64 F->Prop)lower phrase leaf n:let call:=set_locals ls(dec_clock x)in mapped call -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall q u r z,phrase q=true ->reached b call q u ->evaluate(q,u)=(r,z) ->YaZ r ->lower<=clock z ->P u ->P z) -> (forall q g xs u child ll sh o t,leaf g=true ->reached b call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t) ->leaf f=false ->phrase_tree_check phrase leaf(S n)f=true ->QJ.entry_call x f args b ls rt ->evaluate(b,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z.
Proof.
intros call Mu Same Atom Terminal Base Pass(vs&Args&Look&Tick)Eval Flow Cut Live.
rewrite(proj1 Mu:code x=Yi)in Look.
cbn[phrase_tree_check]in Pass;rewrite Base in Pass.
destruct(arithmetic_reader 8 f)eqn:Read in Pass.
{ destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(Yb3 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live). }
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Eq _ _;subst p|discriminate Look].
assert(Plan:Yej b call P b).
{ refine(Y1X b call P _(phrase_tree_check phrase leaf n)b Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped b call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(YdD no_reads YhH a Good s t o(proj1 Ms)Run)D B Old).
- intros a name argv Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbD b call a s name argv body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeoY b call P lower phrase leaf Mu Same Atom Terminal n _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped b call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
End Qb47.
Module Q0j.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU QJ QQ Qdu Qj5 QfQ Qr7 Qfr Qg8 Qaa Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qv5 Qb3q Qab Qaq QcF Qa2 ProtectedGlobal Qb46 QBg QdK Qb0j Qak.
Import QcX Qbn Qhx QCx.
Definition YU3(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a") |_=>false end.
Lemma Y25 q:YU3 q=true ->q=after_block_read.
Proof.
unfold YU3;repeat match goal with| |- context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro H;repeat rewrite Bool.andb_true_iff in H;decompose[and]H;repeat match goal with H0:bool_decide(_=_)=true|- _=>apply bool_decide_spec in H0;subst end;reflexivity.
Qed.
Definition account_leaf f:=existsb(fun k=>bool_decide(f=k))(map strlit["sk_make";"acct_empty"]).
Definition Yuc q:=YU3 q||Yenk q.
Definition Yeoz q g:=account_leaf g=true \/(g=strlit "htab_set" /\exists tab,q=Ylm tab).
Example account_calls_checked:forallb(phrase_tree_check Yuc account_leaf 6) (map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yep0 f:YyI f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->phrase_tree_check Yuc account_leaf 6 f=true.
Proof.
intros Pass NC NB;pose proof account_calls_checked as Pos;rewrite List.forallb_forall in Pos;apply Pos.
unfold YyI in Pass;apply existsb_exists in Pass as(g&In&E);apply bool_decide_spec in E;subst g.
cbn[map List.In]in In|-*;repeat destruct In as[<-|In];intuition congruence.
Qed.
Example empty_account_keys:forallb(fun key=>call_global_check key(preserves_key key 5)(Yh guestFn_acct_empty))dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yep1 {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->QJ.entry_call x(strlit "acct_empty")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg in scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory call a.
Proof.
intros M Enter call Eval Flow scan(Gr&Ix)Region Pl Bo.
destruct(YcN x z(strlit "acct_empty")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&Fit&End&_).
destruct(Y3t(w2n h)call z _ M(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Eval I)as(top&Top&Grow).
destruct(Y3s call z _ M(ex_intro _ h(conj Ptr Al))Eval I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf call z h v M Ptr Max Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
- refine(Yen6 call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h top 48 ltac:(lia)ltac:(lia)ltac:(lia)M Gr Ix Region Ptr Top Align Grow _ D B(fun a Bound _=>Keep a ltac:(lia))).
intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbN k _(YbK k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 M)Eval).
- intros a[L|[_ Bound]];apply Keep;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Import Qb47.
Theorem Yep2 {F}(x z:state 64 F)lower site f args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->YyI f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg in scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg -> (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->scan u ->scan t/\forall a,Yi6 pl bo a ->memory t a=memory u a) -> (forall q g xs u p loc sh o t,Yeoz q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->scan sub ->scan t/\forall a,Yi6 pl bo a ->memory t a=memory sub a) ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory call a.
Proof.
intros M W NC NB Here Enter call Eval Flow Cut scan Init Region Pl Bo Witness Calls.
set(P:=fun s=>scan s/\forall a,Yi6 pl bo a ->memory s a=memory call a).
assert(Non:account_leaf f=false).
{ unfold YyI in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yeoy x z f args body ls rt r P lower Yuc account_leaf 5 M _ _ _ Non(Yep0 f W NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros u t Mu E D B(Gr&Words).
split;[exact(Yzg u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)D B Region Gr)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(Words a A).
- intros a u o t A At Run Out Time(Gr&Words);apply orb_true_iff in A as[A|A].
+apply Y25 in A;subst a.
destruct(Witness u o t At Run Out Time Gr)as(Next&Keep).
split;[exact Next|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
+destruct(Yenl a A)as[tab ->].
destruct(YSD tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
assert(Gsub:scan(set_locals ll(dec_clock u))).
{ exact(Yzg u(set_locals ll(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu eq_refl eq_refl eq_refl eq_refl Region Gr). }
destruct(Calls(Ylm tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time Gsub)as(Next&Keep).
split;[|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
exact(Yzg fin(set_locals(locals u)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl eq_refl Region Next).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time(Gr&Words).
assert(Next:scan t/\forall a,Yi6 pl bo a ->memory t a=memory sub a).
{ destruct(decide(g=strlit "acct_empty"))as[->|Other].
- exact(Yep1 u t xs p loc sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _(M:mapped call)At)En Run Out Gr Region Pl Bo).
- exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Gr). }
split;[exact(proj1 Next)|intros a A;exact(eq_trans(proj2 Next a A)(Words a A))].
Qed.
End Q0j.
Module Q7L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3p QcX Qb3q QSR Qdu QbD Qbc QcZ Qaj Qab QJ Qaq QaV Qbn QaU QfZ QQ QG Qaf Qac Qbs Qae QcB QN QT Q0j Qb46 QBg QPL QdK Qak Qa2 ProtectedGlobal QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition Y9S f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "ws_storage_root_of") ||bool_decide(f=strlit "acct_empty").
Example deployable_body_checked:Ye8 Yme(phrase_tree_check YU3 Y9S 7)deploy=true.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).
Definition Yep3(root:prog 64):=forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->registered z/\forall a,watch a ->memory z a=memory call a.
Definition Yep4(root:prog 64):=Yep3 root/\ (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->registered z/\forall a,watch a ->memory z a=memory x a).
Definition Yep5:=Yep3 deploy.
Definition Yep6:=Yep4 deploy.
Theorem Yep7(root:prog 64) (Checked:Ye8 Yme(phrase_tree_check YU3 Y9S 7)root=true) (Q:state 64 F->Prop)t rv: (forall s z h top,registered s ->table_heap_frame s z h top -> (memory z=memory s \/(reached root entry(Yh guestFn_acct_empty)s/\ exists v,evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) -> (forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->Q call ->Q z) -> (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yep4 root ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time(Updates&Witness)Init InitialQ.
set(P:=fun s:state 64 F=>Q s/\registered s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte(Observe& (Gr&Cat) &W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h(conj Gr Cat)Fr(or_introl Mem)Observe)|].
split;[refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y9S f=true ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe&Reg&W).
unfold Y9S in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter||apply bool_decide_spec in Storage.
+destruct(Updates site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg)as(R&K).
split;[exact(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbD root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbD root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Y3t(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top&Top&Grow).
destruct(Y3s call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbN k _(YbK k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(Yhr call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite<-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YU3 q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->YaZ r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe&Reg&W);apply Y25 in Match;subst q.
destruct(Y4Y x z r(YJ _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:Yej root entry P root).
{ apply(Y1X root entry P Yme(phrase_tree_check YU3 Y9S 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(YdD no_reads YhH p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbD root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YeoY root entry P lower YU3 Y9S M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia) (Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
Theorem Yep8(root:prog 64) (Checked:Ye8 Yme(phrase_tree_check YU3 Y9S 7)root=true) (Q:state 64 F->Prop)t rv: (forall s z h top,registered s ->table_heap_frame s z h top ->Q s ->Q z) -> (forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->Q call ->Q z) -> (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yep4 root ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros Frame;apply(Yep7 root Checked Q t rv).
intros s z h top Reg Heap _;exact(Frame s z h top Reg Heap).
Qed.
End Registration.
End Q7L.
Module Qb48.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qa8 Qat QkK Qel Ql5 QdB Q6e Qiy QD2 Qag QQ QT QJ QU Qae Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Import Q8b QaK Qawb Qcw QEG.
Theorem Yep9 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (forall x,YcM key(Yau dst)x ->exists b n,YnU owns rows b n/\YC b n x) ->w2n key+Yau dst<=dimword 64 ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaD s hp dst ->Ydd s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuV segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Yw6 segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcW t top directory more records zones/\Yp1 hp segments records zones more records zones/\ YaD t top(YdP dst arrays) /\Ydd t top owns(YdP dst arrays::rows) /\ (forall r,List.In r(YdP dst arrays::rows) ->YuV more records zones r) /\ (forall b len a,YeK s hp directory segments records zones b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YnU owns rows b len ->YC b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeK s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydd s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCS s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Yn1 s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,YcM key(Yau dst)x ->exists b n,YnU protected rows b n/\YC b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YeG0 s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yw6 segments hp top).
assert(Shape:more=segments \/(more=Yqj segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yw6;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yp7 s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(Y09 s t hp top directory segments records zones dst(YdP dst arrays)Dir(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb48.
Module Qb49.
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
Open Scope N_scope.
Import alignment.
Import Qau Qbh QeN Qat Qfw QaK QaC QaT Qa8 QT QJ QaP Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit Qab QJ QaK Qat.
Open Scope N_scope.
Import Qbh QbC Qa8 Qln Qiy QBR QoL QwM.
Theorem YepA {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:YcW s hp dir parts records zones ->Yp1 hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YBY s hp parts records zones msg -> (forall a,YC msg 176 a ->memory t a=memory s a) -> (forall warm,List.Forall2(YaV s msg)message_access_rows warm ->(forall r,List.In r warm ->Ybi s hp r) ->forall r,List.In r warm ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->YBY t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Fields Keep.
assert(Below:forall b len,YcL parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcL parts records zones b len ->YcL more rs zs b len).
{ intros b len R;exact(YZs hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom Fields)|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yma s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(Keep warm Bind(fun q J=>proj1(Items q J))r I)).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qb49.
Module Q3n.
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
Import QDs Qhk Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ Ql5 Q6e QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC QIo QbU QJa Qln Qqv QeN Qe3 QIz QYG Qb48.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qcw Q6w Qfr Qb49 Qb3i Qkx.
Theorem YepB(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->Yemm s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaD t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YzH s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0t s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeZ3;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yemn s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhX s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaD s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcM key(Yau item)x ->exists b len,YnU extended peers b len/\YC b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yau item<=dimword 64)by congruence.
destruct(Yep9 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YCc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YWq t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDj s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y09 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcL parts records zones packet(w2n stop-w2n packet) ->YcL more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(YepA s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YC in*;lia].
Qed.
Theorem YepC(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->Yemm s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Init In Supported Slot Fit Query T K V Run.
exact(proj2(YepB track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M Init In Supported Slot Fit Query T K V Run)).
Qed.
Theorem YepD(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof. intros regular base Cover Map Init In Offset;apply(YepC track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover Map Init In(or_introl Offset)). Qed.
Theorem YepE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof. apply(YepD true). Qed.
Theorem YepF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,regular b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V Run.
refine(proj1(YepE s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin Supported Slot Fit _ D K V Run)).
intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
Qed.
End Q3n.
Module Qb4A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaC QaK Qbi Qhx QsM Qat Qau Qbh QZ Qa8 QaT QU QbC QaP.
Import lemmas.
Import Qqv Qbi QsM Qhk Qbl.
Theorem YepG {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->List.In spec(block_rows++[YaJ]) ->Yl s bs(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall h ws,List.Forall2(YaV s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybi s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybq s bs _ _ spec Block Member)as(pre&target&post&Old& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(pre++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(pre++target::tail)).
{ intros q I;exact(proj2(middle_members pre tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(YhX s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(pre++target::tail))by apply in_elt.
assert(Ne:Yq target<>Yq r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yq pre)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base&Width&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents Base Wide b len Seg)as(L&Size&Hi).
exact(Yla s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi(proj1(YfK _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End Qb4A.
Module Qb4B.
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
Import QDs Qhk Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ Ql5 Q6e QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC QIo QbU QJa Qln Qqv QeN Qe3 QIz QYG Qb48.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb49 Qb4A Qb3i Qkx.
Theorem YepH(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaJ]) ->Yl s bs(record_offset br)=Word dst ->Yemg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YzH s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0t s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeZ3;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yemi s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime&Protected).
pose proof(YepG s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhX s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybi s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(Yemh s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yep9 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YCc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YWq t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDj s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y09 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcL parts records zones packet(w2n stop-w2n packet) ->YcL more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(YepA s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YC in*;lia].
Qed.
Theorem YepI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaJ]) ->Yl s bs(record_offset br)=Word dst ->Yemg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof. apply(YepH true). Qed.
Theorem YepJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiE s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Bin Tin Sz D S Row T K V Run.
refine(proj1(YepI s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns(fun _ _ H=>H)M Init Bin D _ T K V Run)).
right;exists tr,src;auto.
Qed.
End Qb4B.
Module Qb4C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7L QcB QaQ Q3n Qb4B QYG Qd6 QaC QbU Qas Qac QQ Qhx Qdp Qyn QaT Qbl Qa0 QJ Qaf Qaq QU QN QT Qat QdK Qak QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qb3g QCx QjA QcC Qav.
Definition YepK q:=match q with|Call _ f _|DecCall _ _ f _ _=>YJr f&&negb(read_mark q) |_=>false end.
Example deploy_reads_only:forallb(YaF YepK YcvA)(functions guestAst)=true/\ excludes_site YepK YcvA deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YWY(p:prog 64):=p=deploy \/p=Yh guestFn_get_account \/p=Yh guestFn_get_pre_state_account.
Lemma Y5n {F}(root:prog 64)(en u:state 64 F)key actual:YWY root ->code en=Yi ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygi YGs(fun _=>false)YJr Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(Yeny root en key C ltac:(destruct Source as[->|[->| ->]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold Yenj in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcO2 in Args;cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(YBs x f _ _ _(YJ _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YWn]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem YepL {F}(root:prog 64)(s u:state 64 F):YWY root ->code s=Yi ->reached root s setter u ->exists field holder tab key,(field=Qhx.Ytp \/field=block_reads) /\ YEW u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygi YGs(fun _=>false)YJr Decl Parents root s u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:Ycv7 args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(Ycv7 args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold Ycv7 in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcO0 ?f ?xs=true|- _=>rewrite(YcO2 f xs H)in Enter;destruct(YBs caller f setter ls rt(YJ _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Definition YepM {F}(en:state 64 F)bs tx msg fence first owns:=exists key(extra:word 64->N->Prop),Ya en(strlit "addr")key/\ Y7 en bs tx msg fence first(fun b len=>owns b len \/extra b len) /\ Yca 20(fun b len=>owns b len \/extra b len)key.
Theorem Y9O {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:YWY root ->mapped en -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yep3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched(arg&Addr&Operand)site f args x body ls rt r z ->At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbD root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YepL root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Effects:YbE z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->YC b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[YEW YWn]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y5n root en call arg key Source(proj1 M)Addr Inside Key)as ->;destruct Operand as(Fit&Words).
exact(YepD false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Build_record_table 8 20 24 32)dst arg(n2w 1)v owns Sub Mx Reg ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y5n root en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(YepH false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YaJ dst arg(n2w 1)v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity)Slot(or_introl Operand)Dst Key Val Ev). }
destruct Effects as(Final&Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b&len&O&C);exact(Keep b len a O C).
Qed.
Theorem YepN {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:mapped en -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yep5 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(Y9O deploy);left;reflexivity. Qed.
End Qb4C.
Module Qb4D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas Qhx Qat Qau Qa0 QbO Qcy Qae QZ Qa8 Qaa QaT QU QbC QaP.
Import lemmas.
Import Qbl.
Import pan_commonProps.
Import Qb3T Q0i QcA.
Theorem YepO {F}(s t:state 64 F)bs tx msg fence first owns bound(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else row<>Ywz) ->Yl s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YRr s tx bound ->Yl t tx 16=Yl s tx 16 ->YRr t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YWU s t tx bound Seed D B Field);intros item Cell Ready.
exact(Yemr s t bs tx msg fence first owns in_block row dst key value ret Ywz 1%nat item bound R Member eq_refl Diff Slot Cell(YaQ s bound item Ready)M T K V Run).
Qed.
Theorem YepP {F}(s t:state 64 F)bs tx msg fence first owns bound:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->YRr s tx bound ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->YRr t tx bound.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxEnd Seed D B Keep.
apply(YWU s t tx bound Seed D B).
- unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywz tx_rows)by(unfold Ywz,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya9 s h bound q r Rq(YaQ s bound r Ready)).
change(Yl s tx 16=Word(Yq q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydo s bound r b len Ready Seg)as(L&H).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
Lemma YQe {F}(s:state 64 F)bs tx msg fence first owns bound hp:Y7 s bs tx msg fence first owns ->Yn s hp ->YRr s tx bound ->YRr s tx hp.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_)Ptr(r&Slot&Ready).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(In:List.In Ywz tx_rows)by(unfold Ywz,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx _ fs _ Tx In)as(pre&q&post&Eq& (_&Field) &_).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(Yl s tx 16=Word(Yq q))in Field.
pose proof(Ya9 s h bound q r Rq(YaQ s bound r Ready)ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L&W&S&Min&K&N&O&End&C).
destruct Rq as(_&_&_&_&_&_&_&Top&_).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End Qb4D.
Module Qb4E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ QG Qab Qac QN QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaC Qdp Qhx Qat Qau Qa0 QZ Qa8 Qaa QaT QU QbU QbC QaP.
Import lemmas.
Import Qbl.
Import QYG Qww Qdj.
Import pan_commonProps.
Import Qb3T Q0i.
Theorem YepQ {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else record_offset row<>32) ->Yl s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->storage_before s tx fence ->Yl t tx 32=Yl s tx 32 ->storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab&TxName& (Dom&Field) &Root&Below&End)Preserve.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(Yemr s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yl s tx 32=Word(Yq q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yq q);split;[rewrite(YDj s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold Yep,Yl in*.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
Import Q7L QcB QaQ QYG Qd6 QaC QbU Qas Qac QQ Qhx Qdp QaT Qbl Qa0 QJ Qaq Qaa QU QN QT Qat QdK Qak QcF.
Import panLang.
Import Qb4C QaU.
Import Qb4D.
Theorem YepR {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:YWY root ->mapped en -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->forall site args x body ls rt r z,reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbE call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) -> (storage_before call tx fence/\YRr call tx bound) ->storage_before z tx fence/\YRr z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg(Storage&Account).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&_&Bl&TxFit&_).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len/\YC b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
destruct(Y9O root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_&Keep).
assert(Preserve:Yl z tx 32=Yl call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:Yl z tx 16=Yl call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbD _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YepL root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEW YWn]in Fields;destruct Fields as(G&_&Slot&Dst&K&Val).
- rewrite Ts in G;injection G as<-;split;[exact(YepQ call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YepO call z bs tx msg fence first owns bound false(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as<-;split;[exact(YepQ call z bs tx msg fence first owns true YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YepO call z bs tx msg fence first owns bound true YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Account Acct).
Qed.
Theorem YepS {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:YWY root ->mapped en -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->forall site args x body ls rt r z,reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbE call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) -> (storage_before call tx fence/\YRr call tx fence) ->storage_before z tx fence/\YRr z tx fence.
Proof. exact(YepR root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qb4E.
Module Qb4F.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas QcA Qcy Qau QbO QbG Qa0 QcP Qat Qfw Qae QaT Qa8 QQ QT QJ QZ QaP Qb2 Qbi QaQ QaE Qit QdB Qbl QbC Qdi Qkx Qb3M QcB Qad Qb3O.
Theorem YepT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:mapped s ->Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->Yyo s t hp log ->Ym6 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IndexGap)Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YP)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcI s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YP b len Own Seg);unfold YU in Far;apply Write;lia. }
assert(Ix:YaD t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydo s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yemc s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Ylx s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(conj Packet IndexGap).
Qed.
Theorem YepU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:mapped s ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->owns log YP -> (forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->memaddrs t=memaddrs s ->be t=be s ->Yyo s t hp log ->YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Gr&Cat)Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(YXq s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);apply Names;cbn;tauto.
- pose proof Gr as(h&os&fs&ws0&Ph&_&_&_&Tf&MF&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as<-.
refine(YepT s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop(proj1 Span)ltac:(lia)Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.
Import Q0i Qww Qaa.
Theorem YepV {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:Y7 s bs tx msg fence first owns ->Yn s hp ->owns log YP ->w2n log+YP<=w2n tx ->w2n cap<=w2n hp ->storage_before s tx fence ->YRr s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yyo s t hp log ->storage_before t tx fence/\YRr t tx cap.
Proof.
intros(h&os&fs&ws&H&_&_&Bt&Tf&MF&Ff&Fh&_&_&_&Tx&_&Group&_)Ptr Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as<-;split.
- apply(YEq s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(YWU s t tx cap Account Dom Byte).
+unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
+intros item Field Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywz tx_rows)by(unfold Ywz,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(Same:q=item).
{ apply(Ya9 s h cap q item Rq(YaQ s cap item Ready)).
change(Yl s tx 16=Word(Yq q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(Ydo s cap item b len Ready Seg);apply Write;unfold YU in Far;lia.
Qed.
End Qb4F.
Module QIq.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdp QZ QT QU Qav Qam QcC Qd2 QbL Qab Qaf Qaq QJ QN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition journal_set_entry(p:prog 64):bool:=match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get") |_=>false end.
Local Definition YepW(e:exp 64):bool:=match e with|panLang.Load One addr=>match addr with|Op asm.Add args=>match args with| [a;b]=>match a with|Var Global g=>match b with|Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16) |_=>false end|_=>false end|_=>false end|_=>false end|_=>false end.
Local Definition YepX key(e:exp 64):bool:=match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition YepY(xs:list(exp 64)):bool:=match xs with[field;key;value]=>YepW field&&YepX(strlit "addr")key&&YepX(strlit "a")value|_=>false end.
Local Definition YepZ:=[Ybb(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition Yepa(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "jset")&&negb(YepY xs) |_=>false end.
Local Definition Yepb:=Eval vm_compute in call_closure 5000[](Qd2.callees commit).
Local Definition Yepc f:=existsb(fun k=>bool_decide(k=f))Yepb.
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Example commit_jset_checked:forallb(Yrn journal_set_entry is_jset)(functions guestAst)=true/\ forallb(YaF(Yip journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip journal_set_entry(fun _=>false))(fun _=>true)commit=true/\ journal_set_entry commit=false/\journal_set_entry jset=true/\ forallb(YaF Yepa Yepc)(functions guestAst)=true/\ excludes_site Yepa Yepc commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_set_decl:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yepd e:YepW e=true ->e=Ybb(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[YepW]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.
Local Lemma Yepe key e:YepX key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.
Local Lemma Yepf xs:YepY xs=true ->xs=YepZ.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[YepY];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(Yepd a Field),(Yepe _ _ Key),(Yepe _ _ Value).
reflexivity.
Qed.
Theorem Yzq {F}(en s:state 64 F)tx:code en=Yi ->reached commit en jset s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->exists tab key value,memaddrs s(tx+n2w 16)%w/\Yl s tx 16=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Ygi journal_set_entry(fun _=>false)is_jset Decl Parents commit en s jset Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaU Yepa Yepc Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=YepZ).
{ apply Yepf;destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];cbn[Yepa]in Good;apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Ybb(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcO6 caller(strlit "ts")16 ptr E)as(holder&tab&T&Access&Cell& ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as<-.
destruct(eval caller(Var Local(strlit "addr")))as[key|]in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "a")))as[value|]in Args;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ Path),journal_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end; [injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? C Rest3];subst.
destruct(YfD key(eq_sym B))as(k& ->).
destruct(YfD value(eq_sym C))as(v& ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End QIq.
Module QHR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qav QbH QaO Qd2 Qaf QJ QN.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation destroy:= (Yh guestFn_destroy_account).
Local Abbreviation account:= (Yh guestFn_set_account).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".
Local Definition journal_set_entry(p:prog 64):bool:=match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get") |_=>false end.
Local Definition outside_names:=Eval vm_compute in call_closure 5000[] (List.map strlit["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition Yepg(e:exp 64):bool:=match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=match args with| [a] =>bool_decide(f=strlit "destroy_account")&&Yepg a| [a;_] =>bool_decide(f=strlit "set_account")&&Yepg a| [_;a;_] =>bool_decide(f=strlit "jset")&&Yepg a|_=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=negb(journal_set_entry p)&&match p with|Seq a b=>framed addr a&&follows_addr a&&follows_addr b|If _ a b=>follows_addr a&&follows_addr b|Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b|DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b|Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args|Call(Some(_,Some _))_ _|While _ _=>false|_=>true end.
Local Definition Yeph:=match jset with|DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b|_=>false end.
Local Example commit_key_checked:forallb(YaF journal_set_entry outside)(functions guestAst)=true/\ follows_addr commit=true/\follows_addr destroy=true/\follows_addr account=true/\ journal_set_entry jset=true/\Yeph=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example commit_key_declarations:FLOOKUP Yi(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\ FLOOKUP Yi(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\ FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions Yi evaluate.
Local Strategy opaque[outside].
Local Lemma Yepi e:Yepg e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[Yepg].
intro E;apply bool_decide_spec in E;now subst.
Qed.
Local Lemma Yepj {F}(s:state 64 F)f args body ls rt w:code s=Yi ->forwarded f args=true ->Ya s addr w ->entry_call s f args body ls rt -> (body=jset/\Ya(set_locals ls(dec_clock s))key w) \/ (follows_addr body=true/\Ya(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr(vs&Args&Lookup&Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;apply Yepi in Arg;subst;unfold Ya in Ptr;cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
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
Local Definition Yepk {F} p(s:state 64 F)w:= (p=jset/\Ya s key w) \/ (follows_addr p=true/\Ya s addr w) \/excludes_site journal_set_entry outside p=true.
Local Lemma Yepl {F} p(s:state 64 F)q u w:code s=Yi ->follows_addr p=true ->Ya s addr w ->child_run p s q u ->Yepk q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold Yepk.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y4M _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame&_) &Next).
right;left;split;[exact Next|].
unfold Ya;rewrite(Ybf _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst[[tag[n h]]|]]|];try discriminate Check;apply orb_true_iff in Check as[Outside|Forward].
all:try solve[right;right;eapply YeP;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(Yepj _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside&_) &_).
right;right;eapply YeP;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_&Keep) &Next).
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y4M _ _ _ _ Keep);exact Ptr.
Qed.
Theorem YyM {F}(en s:state 64 F)w:code en=Yi ->Ya en addr w ->reached commit en jset s ->Ya s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->Yepk p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(YJ _ _ Code _ _ Reach)as C.
destruct IH as[(-> &_)|[(Follow&Same)|Excluded]].
+right;right.
assert(Desc:Yeph=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[Yeph Yh guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside&Suffix);inversion Step;subst;[|exact Suffix].
eapply YeP;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+exact(Yepl p u q v w C Follow Same Step).
+right;right;exact(YAN _ _(proj1 commit_key_checked)_ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_&Key)|[(Bad&_)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End QHR.
Module Q5S.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw Qae QaC QaT Qa8 QU QQ QT QJ QZ QaP Qb2 QaE Qit QdB QcB Q0i Qac Qab Q6w Qb4E Q3n Qkq Qb4F QIq QHR QkY Qww Qd6 QbU Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YRr s tx hp.
Theorem Yepm {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->commit_rows t tx fence/\reg t/\forall b len a,owns b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap(Storage&hp&H&Account)Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
destruct(Yzq entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(YyM entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Y0w commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YepU s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(YepV s en bs tx msg fence first owns h log h(proj1 R)H Jown After(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty&Ready).
assert(TxWord:forall i,i<=64 ->Yl en tx i=Yl s tx i).
{ intros i Bound;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yl en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:Yemm en Ywz tab).
{ apply(Yemq en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as<-;lia. }
assert(Member:List.In Ywz tx_rows)by(unfold Ywz,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(YepB false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop Ywz tab key val v owns Base Me Ren Member Strong Field(proj1 Q)(proj2 Q)T K V Exec)as((hi&row&Hp&Address&New) &Rfin&Cells).
assert(Slots:forall i,i<=64 ->Yl fin tx i=Yl en tx i).
{ intros i Bound;unfold Yl;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(YepQ en fin bs tx msg fence first owns false Ywz tab key val v(proj1 Ren)Member ltac:(discriminate)Field Me T K V Exec Empty(Slots 32 ltac:(lia))). }
split.
- change(commit_rows(Yj t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(Yl fin tx 16=Word(Yq row));rewrite Slots by lia;congruence.
- split;[exact(Ygz fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(Yj t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Q5S.
Module QE7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qag Qd2 QJ QN.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition transfer_table_bindings:=List.map strlit["bs";"ts";"sk_buf";"journal";"journal_cap"].
Local Definition Yepn p:=call_closure 5000[](Qd2.callees p).
Local Definition Yepo:=Eval vm_compute in Yepn commit.
Local Definition clear_names:=Eval vm_compute in Yepn clear_storage.
Local Definition move_names:=Eval vm_compute in Yepn move.
Local Definition Yepp p allowed key:=forallb(Qag.entry_ok key allowed)(functions guestAst) &&keeps_key key allowed p.
Local Definition Yepq p(names:list funname):=forallb(Yepp p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.
Local Example transfer_bindings_checked:Yepq commit Yepo=true/\ Yepq clear_storage clear_names=true/\ Yepq move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi Yepo clear_names move_names.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Local Lemma Yepr {F}(en s:state 64 F)root site names key:Yepq root names=true ->code en=Yi ->reached root en site s ->List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold Yepq in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(Yai _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.
Theorem YnC {F}(en s:state 64 F)root site: (root=commit \/root=clear_storage \/root=move) ->code en=Yi ->reached root en site s ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C&D&M).
destruct Scope as[->|[->| ->]].
- exact(Yepr en s commit site Yepo key C Code Visit Key).
- exact(Yepr en s clear_storage site clear_names key D Code Visit Key).
- exact(Yepr en s move site move_names key M Code Visit Key).
Qed.
End QE7.
Module Qb4G.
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
Import QaX QaM Qgb Qae Qbs QaH QU Qaa QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ Qkx.
Import Qas QKn ProtectedGlobal Qa2 Qae QU Qaa QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qqv QaQ Q7F QCk QbK.
Example collision_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ytv)YrX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeps {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->empty_word s ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->evaluate(Ytv,s)=(Some(panSem.Return rv),t) ->Y7 t bs tx msg fence first owns/\ Ym6 t bs pl rows n bo arr tx log buf ws dir floor packet bytes/\ forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbN k _(YbK k 5)Ytv(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YX4 ->scalar_field[]e).
{ intros d e I;cbn[YX4 List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbSC YX4 s t packet rv Out Empty Fields Run)as(_&Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YX4 List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yo in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YeDV s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+refine(YemZ s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+intros a Small;apply Keep;[lia|now left].
Qed.
End Qb4G.
Module Qb4H.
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
Import Qbv QCZ QnS QaX QaM Qgb Qak Qbs QaV QaH QcG QRE QZ QU Qac QQ QG QN QT QJ Qaf Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbw QGe QCk QbK QaB Qax QlA Qv9 QrZ.
Local Opaque YCT create_branch Ytv YdR Yk0 guestAst.
Lemma Yept {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.
Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,Yj v=Yj u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:Ya s(strlit "out")packet.
Theorem Yepu(Q:state 64 F->Prop)t r: (forall u v,Yj v=Yj u ->Q u ->Q v) ->evaluate(create_branch,s)=(r,t) ->finishes r ->P s -> (forall ls rt mid val,let en:=set_locals ls(dec_clock s)in QJ.entry_call s(strlit "account_deployable")YEs(Yh guestFn_account_deployable)ls rt ->reached create_branch s(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->clock t<=clock mid ->P en ->P mid/\Q mid/\empty_word mid) -> (forall en mid val,reached create_branch s(Yh guestFn_process_create_message)en ->evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->clock t<=clock mid ->(forall ptr,Ya s(strlit "msg")ptr ->Ya en(strlit "msg")ptr) ->Q en ->P en ->P mid) -> (forall en mid val,reached create_branch s Ytv en ->Ya en(strlit "out")packet ->empty_word en ->evaluate(Ytv,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->P t/\(r=None ->Ya t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If YCT Ytv Skip)creation_call)in*.
assert(Split:exists vs pc ls rt val mid last,extra.OPT_MMAP(eval s)YEs=Some vs/\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=YcU s last(strlit "dep")).
{ destruct Good as[->|(v& ->)];[exact(Yhp _ _ _ _ _ _ _ Run)|exact(Ybc _ _ _ _ _ _ _ _ Run)]. }
destruct Split as(vs&pc&ls&rt&val&mid&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;set(after:=set_var(strlit "dep")val(set_locals(locals s)mid))in*.
assert(Clock:clock s<>0/\shape_of val=One/\shape_of val=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)eqn:Tick.
- destruct Good as[->|(v& ->)];discriminate Run.
- rewrite fix_clock_evaluate in Run;fold en in Run;rewrite Body in Run;destruct(_&&_)%bool eqn:B in Run.
+apply andb_true_iff in B as(A&B);apply bool_decide_spec in A,B;apply N.eqb_neq in Tick;auto.
+destruct Good as[->|(v& ->)];discriminate Run. }
destruct Clock as(Tick&Sh&Shape).
assert(Enter:QJ.entry_call s(strlit "account_deployable")YEs(Yh guestFn_account_deployable)ls rt)by(exists vs;auto).
assert(At:reached create_branch s(Yh guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time(Frame s en eq_refl Initial))as(Ok&Between&Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If YCT Ytv Skip)after)by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If YCT Ytv Skip).
assert(Guard:exists w,eval after YCT=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after YCT)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v& ->)];discriminate Tail. }
destruct Guard as(w&G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then Ytv else Skip,after))by(exact(Yept after YCT w Ytv Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s Ytv after)by(pose proof(branch_run YCT Ytv Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(Ytv,after))as[[res|]z]eqn:Writes.
+injection Tail as<- <-;destruct Good as[Bad|(v&E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z(YcU s z(strlit "dep"))eq_refl(Collision after z v Here Oa Empty Writes Pa))|discriminate].
+exfalso;exact(Y5w Ytv eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v& ->)];[|exfalso;exact(YiD creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(Yql _ _ _ _ _ Tail)as(args&b&env&sh&value&z&A&L&B& ->).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Call))D L)as ->.
set(child:=set_locals env(dec_clock after))in*.
assert(Here:reached create_branch s(Yh guestFn_process_create_message)child)by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(YA6 _ _ _ _ _ Tail)))]).
pose proof(YaP _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,Ya s(strlit "msg")ptr ->Ya child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:Ya after(strlit "msg")ptr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(YJ _ _(proj1 M)_ _ Call)in Lookup.
destruct(Qbw.Yeb _ _ _ _ _ _ _ _ D Lookup)as(m& -> &ChildLocal&_).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z(YcU s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep"))eq_refl(Create child z value Here B End ChildMsg(FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply Ycy;[discriminate|];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.
End Creation.
Lemma Yepv {F}(s t:state 64 F)msg rv:Ya s(strlit "msg")msg ->Yl s msg 24=Word(n2w 0) ->evaluate(YdR,s)=(Some(panSem.Return rv),t) ->eval s YM3=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 YrY),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YM3)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal Y1Z(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y1Z)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJV s _ 24 v V)as(m&Ptr&Read);unfold Ya in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as<-.
rewrite Cell in Read;injection Read as<-;exact(eq_sym G).
Qed.
Theorem Yepw {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):mapped s ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->Yl s msg 24=Word(n2w 0) ->evaluate(YdR,s)=(Some(panSem.Return rv),t) ->P s -> (forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->P mid/\(r=None ->Ya mid(strlit "out")packet)) -> (forall post,reached YdR s Yk0 post ->evaluate(Yk0,post)=(Some(panSem.Return rv),t) ->Ya post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(Yepv s t msg rv Msg Zero Run)as Guard.
set(sel:=If YM3 create_branch YLb).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 YrY)in Whole;change(evaluate(Seq sel Yk0,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl(or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached YdR s Yk0 mid)by(rewrite(proj2 YrY);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl(or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live&O).
exact(Results mid At Whole(O eq_refl)Live).
Qed.
End Qb4H.
Module QTc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG QY Qab QU Qbv Qxa Qb3W QaC QaQ QbU Qas Qt8 Qkx QaP Qbs QJ QZ Qiz QaH Qhj QQ Qac Qkq QT Qj5 Qb4G Qb4H QGe Q7F QbJ QbK QaX.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydl bo arr)).
Definition Yepx msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in((child=Yh guestFn_account_deployable/\seed en packet stop) \/ (child=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->(child=Yh guestFn_account_deployable ->bridge mid packet stop) /\registered mid/\forall a,watch a ->memory mid a=memory en a.
Theorem Yepy msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop): (forall s t packet stop,Yj t=Yj s ->bridge s packet stop ->bridge t packet stop) ->mapped start ->empty_word start -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yepx msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YdR route msg packet ->reached QG.entry_call start YdR route ->evaluate(YdR,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) -> (forall ls rt,QJ.entry_call route(strlit "account_deployable")YEs(Yh guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->registered route ->registered last/\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s/\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yj v=Yj u ->P u ->P v).
{ intros u v E(T&W);split;[exact(Ygz u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdR route create_branch route).
{ rewrite(proj2 YrY);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yepv route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yh guestFn_account_deployable/\seed en packet stop) \/(p=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=Yh guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T(Reg&W).
destruct(Calls en mid p v packet stop Kind ltac:(destruct Origin as(site&ls&ret&V&E&R&C&N&Hp&Path);exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To))))))))) (reached_trans _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next&R&K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(Yepw route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(Yepu route packet P Fr Mr Out(fun s=>bridge s packet stop)mid r(fun u v=>FrameBridge u v packet stop)Ev Good I _ _ _).
+intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live)as(Next&Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(YtR _ en z _(strlit "evm_empty") (YrR _ _ _ _ _(reached_trans _ _ _ _ _ _ Outer To)Empty)Ex).
+intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live)).
+intros en z v To Output E Ex((Tables&Catalog) &W).
destruct(Yeps en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)as(T&C&K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output((Tables&Catalog) &W).
destruct(Yema post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T&C&K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.
End Creation.
End QTc.
Module Qdv.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw QaT Qa8 QN QT QJ QaP QaE Qit QdB QcB Qab QHR.
Import panLang.
Import Qbs Qa7 Qez Qag Qt8 Qj5 Qiz QaE QTc.
Definition YbF {F}(s:state 64 F)log:=FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)).
Definition YbX(bs tx log bo arr:word64)floor:=w2n bs+80<=w2n log/\w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\ w2n arr+128<=w2n tx/\w2n arr+128<=floor.
Lemma Yepz {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:Ylu bo arr pl rows n bs(fun x=>x=ws)s ->YenG bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->YbF s log/\YbX bs tx log bo arr floor.
Proof.
intros(_&All)(_&_&_&_&Geo&Sk&J&_).
destruct(All ws eq_refl)as(_&idxJ&_);destruct idxJ as(idx&hp&key&j&owner&tab&_&Key&Log&Cap&_&After&End&Gap&_).
rewrite Sk in Key;injection Key as<-;rewrite J in Log;injection Log as<-.
destruct Geo as[Buf[BsLo Tail]KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold YbX;repeat split;lia].
Qed.
Definition YW9(p:prog 64):=keeps_key(strlit "journal")Ydx p=true/\ keeps_key(strlit "journal_cap")Ydx p=true.
Lemma YmB {F} p(s:state 64 F)q t log:code s=Yi ->YW9 p ->reached p s q t ->YbF s log ->YbF t log.
Proof.
intros C(J&Cap)At(Name&Limit);split.
- rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C J At));exact Name.
- rewrite(proj2(Yai _ _(proj2(proj2 journal_globals_fixed))_ _ _ _ C Cap At));exact Limit.
Qed.
Lemma Yeq0 {F} p(s t:state 64 F)r log:code s=Yi ->YW9 p ->evaluate(p,s)=(r,t) ->YbF s log ->YbF t log.
Proof.
intros C(J&Cap)Ev(Name&Limit);split.
- rewrite(Yap _ _(proj2(proj1 journal_globals_fixed))(p,s)C J _ _ Ev);exact Name.
- rewrite(Yap _ _(proj2(proj2 journal_globals_fixed))(p,s)C Cap _ _ Ev);exact Limit.
Qed.
End Qdv.
Module Q9N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qbs QQ ProtectedGlobal.
Import Qff QaU QeU Qf6 QbK QaF Qaz Qap Qaj Qej.
Local Opaque Yi guestAst evaluate dispatcher.
Import QE8.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s/\Yg8 s ev/\Yc8 s bs pl rows n bo arr tx log builder msg fence first.
Import QLm QsB Qcn Qas.
Theorem Yeq1 {F}(s t:state 64 F)ev rec op fuel:Yxy YcP fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=YaY s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ya7 z ev rec/\(forall k,List.In k YSs ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold Yxy in Static;destruct(Yge op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(YlD _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Yub p en z ev rec fuel r Static M Fr(YiI s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Q9N.
Module Q9O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU Qf6 QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QE8 QsB Qcn QarL.
Lemma Yeq2 {F}(s t:state 64 F)ev rec hp op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->Yn s hp ->w2n hp<=w2n Yy -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->Ya7 z ev rec/\(forall k,List.In k YSs ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=YaY s op)in*.
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n Yy)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Theorem Yeq3 {F}(s t:state 64 F)ev rec hp b:95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(Yeq2 s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(Ye1L b(YaY s(n2w b))z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Q9O.
Module Qb4I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QaU QbK Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6 QLm QsB Qcn Qy9 QadS.
Theorem Yeq4 {F}(s t:state 64 F)ev rec hp r:mapped s ->YH ev ->Ya7 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YdC9,s)=(r,t) ->Yah r ->Ya7 t ev rec/\(forall k,List.In k YSs ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr(V&C&B&Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdCA,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCC s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCE s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdV x u(w2n hp)32/\evaluate(YdCB,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCD x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCF x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ya7 u ev rec).
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Yub YdCB u z ev rec 2 r calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as(St&Keys&Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YiI z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yy)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qb4I.
Module Qb4J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qff Qac QeU Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6 QLm QsB Qcn Qb4I QadT Qdu Q26 Qbc.
Definition Yeq5 {F}(origin x:state 64 F)ev rec(hp:word 64):=Ya7 x ev rec/\(forall k,List.In k YSs ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=w2n hp ->memory x a=memory origin a.
Lemma Yeq6 {F}(origin x y:state 64 F)ev rec hp:Yx y=Yx x ->Yeq5 origin x ev rec hp ->Yeq5 origin y ev rec hp.
Proof.
intros Same(S&K&W);split;[exact(YiI x y ev rec Same S)|split].
- intros k InK;rewrite(f_equal snd Same:globals y=globals x);exact(K k InK).
- intros a Low;rewrite(f_equal fst Same:memory y=memory x);exact(W a Low).
Qed.
Theorem Yeq7 {F}(s t:state 64 F)ev rec hp r:mapped s ->YH ev ->Yn s hp ->w2n hp<=w2n Yy ->Ya7 s ev rec ->evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaZ r ->Yeq5 s t ev rec hp.
Proof.
intros M Fr Hp Hi St Run Flow;set(root:=Yh guestFn_op_calldataload)in*.
set(P:=fun x=>Yeq5 s x ev rec hp).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Yeq6 s x y ev rec hp E)).
assert(Join:forall x y,P x ->Yeq5 x y ev rec hp ->P y).
{ intros x y(_&K&W)(Sy&Ky&Wy);exact(conj Sy(conj(fun k I=>eq_trans(Ky k I)(K k I))(fun a L=>eq_trans(Wy a L)(W a L)))). }
assert(Short:forall x y:state 64 F,Ye0X x ev rec y ->Yeq5 x y ev rec hp).
{ intros x y(S&K&W);split;[exact S|split;[exact K|intros a Low;apply W;change(w2n Yy)with scratchStart in Hi;lia]]. }
refine(YdC5 root s P Move _ _ _ _ M root QadT.calldata_load_checked s r t(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+unfold ProofBatch0057.QadT.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:Yn x hp)by(unfold Yn;rewrite(proj1(proj2 L))by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(QadT.calldata_suffix_exits x z E)].
apply(Yeq4 x z ev rec hp(Some o)(path_mapped _ _ _ _ M At)Fr(proj1 L)Hx Hi E);destruct o;exact Good||contradiction.
+apply Short;exact(Yub q x z ev rec 2 out Chk(path_mapped _ _ _ _ M At)Fr(proj1 L)E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt out z At L Enter E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
refine(Yeq6 s x z ev rec hp _ L). exact(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z out(proj1 Mx)E).
+refine(YpZ root s P Move YcP _ M 2 site f args Write Here).
intros site' g argv C H' x body ls rt out z At L Enter E Good.
apply(Join x z L),Short.
exact(YEH root s x ev rec M Fr site' g argv C H' x body ls rt out z At(conj(proj1 L)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter E Good).
Qed.
End Qb4J.
Module Q9Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QarN Qcn QsB QfD Qb4J Qxe Q9O Qad Qae.
Local Transparent dispatcher Yi.
Lemma Yeq8: (exists cost,Yge(n2w 53)dispatcher=Some(cost,Some(Ykk(strlit "op_calldataload")))) /\ lookup_code Yi(strlit "op_calldataload") (@nil(panSem.v 64))=Some(Yh guestFn_op_calldataload,(FEMPTY,One)).
Proof.
split;[vm_compute;eexists;reflexivity|].
unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Yeq9 {F}(s t:state 64 F)ev rec hp:eval s Yaq=Some(ValWord(n2w 53)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi;apply(Yeq2 s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r Run Good;set(en:=YaY s(n2w 53))in*;destruct Yeq8 as(Route&Look).
apply(YzX en z _ _ _(fun x=>Yeq5 s x ev rec hp)r Route Look eq_refl M(fun x y=>Yeq6 s x y ev rec hp));[|exact Run|exact Good].
intros t' out Body Flow;apply(Yeq7(set_locals FEMPTY(dec_clock en))t' ev rec hp out M Fr Hp Hi St Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End Q9Z.
Module QuN.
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
Import QT QN QJ Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsL QZ.
Import asm.
Import QzF Qmk QE6 Qc2 QiF Qab QaU.
Local Abbreviation guard_body:=(Yh guestFn_require_not_static).
Definition YeqA:exp 64:=panLang.Load One(Op Add[YgZ 112;panLang.Const(n2w 144)]).
Definition YeqB {F}(s:state 64 F)ev msg flag:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memaddrs s(ev+n2w 112)%w/\Yl s ev 112=panSem.Word msg/\ memaddrs s(msg+n2w 144)%w/\Yl s msg 144=panSem.Word flag/\flag<>n2w 0.
Lemma YeqC {F}(s:state 64 F)ev msg flag:YeqB s ev msg flag ->eval s YeqA=Some(ValWord flag).
Proof.
intros(Ev&D&M&Dm&Cell&NZ);pose proof(Ye4 s ev 112 msg Ev D M)as Read.
unfold YeqA;cbn[eval extra.OPT_MMAP];rewrite Read.
change(mem_load One(word_add msg(word_add(n2w 144)(n2w 0))) (memaddrs s)(memory s)(structs s)=Some(ValWord flag)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Ok|Bad];[unfold Yl in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma YeqD {F}(s:state 64 F)ev msg flag:YeqB s ev msg flag ->evaluate(guard_body,s)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 8))),empty_locals s) \/evaluate(guard_body,s)=(Some Error,s).
Proof.
intros S;pose proof(YeqC _ _ _ _ S)as Read;destruct S as(_&_&_&_&_&NZ).
assert(G:eval s(Cmp NotEqual YeqA(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
change guard_body with(Seq(If(Cmp NotEqual YeqA(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 8)))panLang.Skip)(panLang.Return(panLang.Const(n2w 0)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(eshapes s)(strlit "EvmErr"));[destruct(_&&_)%bool|];auto.
Qed.
Definition static_check:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma Yxw(f:mlstring)(body:prog 64):FLOOKUP Yi f=Some([],(body,One)) ->lookup_code Yi f([]:list(panSem.v 64))=Some(body,(FEMPTY,One)).
Proof. unfold lookup_code;intros Fn;rewrite Fn;repeat match goal with|-context[bool_decide ?P]=>let B:=fresh in assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. Qed.
Theorem YeqE {F}(s t:state 64 F)ev msg flag tail r:code s=Yi ->YeqB s ev msg flag ->evaluate(Seq static_check tail,s)=(r,t) ->Yah r ->r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yj t=Yj s.
Proof.
intros Code Static Run Good;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn static_check)in Run;cbn[static_check evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:lookup_code Yi(strlit "require_not_static")([]:list(panSem.v 64))=Some(guard_body,(FEMPTY,One)))by(apply Yxw;vm_compute;reflexivity).
rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(YeqD(set_locals FEMPTY(dec_clock s))ev msg flag Static)as[R|R];rewrite R in Run;injection Run as<- <-;[split;reflexivity|contradiction].
Qed.
End QuN.
Module Qb4K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QdM QZ Qaa QbK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdM Qmk Qj4 QaN Qbb.
Import asm.
Import lemmas.
Import Qad0 QaNU Qa1 Qbe Qc2 Qbm Qar1 QYc QaP.
Lemma YeqF {F}(s t:state 64 F)ev rec parent base cap dst a e r:YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Yl s ev 8=panSem.Word base ->Yl s ev 232=panSem.Word cap ->w2n base<=w2n dst ->w2n dst+32<=w2n base+32*w2n cap ->eval s a=Some(ValWord dst) ->(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->YMh s ev rec parent ->evaluate(panLang.Store a e,s)=(r,t) ->YMh t ev rec parent/\Yl t ev 8=panSem.Word base/\Yl t ev 232=panSem.Word cap.
Proof.
intros Fr Fp Gap Above Ptr Cap Lo Hi A Width((Ev&C&Empty&Stack) &Bank&P)E.
destruct Stack as(b&h&c&fp&top&B&H&K&Size&Limit&Floor&Fit&T&FpKey&FL&FT&Top).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-.
destruct Bank as(b' &c' &top' &B&K&T' &Below&Apart).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-;rewrite T in T';injection T' as<-.
destruct(YNo a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
assert(Header:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Keep;right;rewrite Yo by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia));auto].
split;[|split].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
exists base,h,cap,fp,top;rewrite(Header 8 ltac:(lia)),(Header 16 ltac:(lia)),(Header 232 ltac:(lia)),Gl;repeat split;try assumption;lia.
- exists base,cap,top;rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia)),Gl;auto 7.
- apply(holds_local _(memory s)(memory t));[|exact P];intros addr In.
pose proof(Ydyj parent ev rec addr Fp Gap Above In);apply Keep;unfold YmA;lia.
Qed.
Lemma YeqG {F}(s t:state 64 F)ev rec parent i j sp rv:mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YMh s ev rec parent ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YMh t ev rec parent.
Proof.
intros M Fr Fp Rec Above I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yl s ev k=panSem.Word v ->eval s(Ybb(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Ye4 s ev k v Ev);[apply(Ycn s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybb(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybb(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybb(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdB3(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaT).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaT]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdB5 s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdB4 base sp i);set(pb:=YdB4 base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdB3(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdB5 s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcS8 _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcS8 _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcV _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcV _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdB6 base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdB6 base sp j cap ev Gap Size Lj)as(LoB&HiB).
assert(Bound:forall k,w2n k<w2n sp ->w2n(YdB4 base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YdB4;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
destruct(YeqF s6 u ev rec parent base cap pa _ _ None Fr Fp Rec Above Ptr Cap LoA(Bound i Li)A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB)Live WriteA)as(Lu&Pu&Cu).
destruct(Ybm _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YeqF u z ev rec parent base cap pb _ _ None Fr Fp Rec Above Pu Cu LoB(Bound j Lj)B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;exact Lz|discriminate End].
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
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal Qad.
Import QaU Qf6 QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QME Qbb Qa6 QaY Q0W Q23 Q3a Qag Qar1 QLY Qar2 QK7 QCs.
Lemma YeqH {F}(s t:state 64 F)ev rec parent hp nbytes r:mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YMh s ev rec parent ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->YMh t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVh s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRJ,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ydyn(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(Ydyn(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yig s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(YdzP u t ev rec parent hp nbytes r(YI _ _ _ _ E M)Fr Fp Low Gap Above(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem YeqI {F} b(s t:state 64 F)ev rec parent hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YMh s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YMh t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(Ybto b Range)as L.
unfold routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlD _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Ybtr b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YbuA b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
apply(YdzL u t ev rec parent End);exact(YeqH en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem YeqJ {F}(s t:state 64 F)ev rec parent hp b:YdBG b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YMh s ev rec parent ->evaluate(Yz,s)=(None,t) ->YMh t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(YdzN s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YMh z ev rec parent).
{ intros z r Run Good;exact(YeqI b en z ev rec parent hp r(conj A B)eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(YdzL u t ev rec parent(f_equal(@Yx _)End)).
exact(YdzM entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qb4L.
Module Qb4M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import QTY QuN.
Definition YeqK:list N:=[85;93;240;245;255].
Definition YeqL(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma YeqM b:List.In b YeqK ->exists f tail,QTY.routed_leaf b=Some(YeqL f) /\ lookup_code Yi f([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with| |- context[QTY.routed_leaf 85]=>exists(strlit "op_sstore") | |- context[QTY.routed_leaf 93]=>exists(strlit "op_tstore") | |- context[QTY.routed_leaf 240]=>exists(strlit "op_create") | |- context[QTY.routed_leaf 245]=>exists(strlit "op_create2") | |- context[QTY.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply Yxw;vm_compute;reflexivity].
Qed.
Theorem YeqN {F} b(s t:state 64 F)ev msg flag r:List.In b YeqK ->Ya s(strlit "op")(n2w b) ->code s=Yi ->YeqB s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->Yah r ->r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yj t=Yj s.
Proof.
intros Byte Op Code Static Run Good;destruct(YeqM b Byte)as(fn&tail&L&Fn).
unfold QTY.routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlD _ _ _ R s Op)as(_&Path&_);rewrite Path in Run.
unfold YeqL in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in*.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as<- <-;contradiction].
- destruct(YeqE en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as<- <-;destruct(YeqE en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
Qed.
End Qb4M.
Module Qb4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import asm.
Import panLang.
Import Qam Qa4.
Import lemmas.
Import QbZ QUL QuN.
Local Opaque Yi evaluate dispatcher.
Lemma YeqO f args tail params b sh:FLOOKUP Yi f=Some(params,(b,sh)) ->Yd94 b ->Yd94(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I||reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Lemma YeqP k sh e tail:Yd94 tail ->Yd94(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I||reflexivity].
lazymatch goal with|-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.
Definition YeqQ(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma YeqR {F}(s t:state 64 F)r:code s=Yi ->evaluate(static_check,s)=(r,t) ->Yj t=Yj s/\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@YCa F _(fun x:state 64 F=>x)YeqQ _ static_check ltac:(vm_compute;reflexivity)s t r C Run).
Unshelve.
intros f H;unfold YeqQ in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP Yi(strlit "require_not_static")=Some([],(Yh guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exact(@YCa F _(fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_require_not_static)eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.
Lemma YeqS tail:Yd94 tail ->Yd94(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(YeqR s u r C Guard)as(Same&Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _(Bad _ eq_refl))].
- assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yj u)(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.
Fixpoint rejection_check(fuel:nat)(p:prog 64):bool:=if Yd96 p then true else match fuel with O=>false|S d=>match p with|Dec _ _ _ tail=>rejection_check d tail|Seq(Call(Some(None,None))f args)tail=>if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)then rejection_check d tail else match FLOOKUP Yi f with Some(_,(b,_))=>rejection_check d b|None=>false end|_=>false end end.
Local Opaque Yd96 Yd94.
Lemma YeqT fuel p:rejection_check fuel p=true ->Yd94 p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if Yd96 p then true else false)=true ->Yd94 p).
destruct(Yd96 p)eqn:First;[intros _;exact(Yd97 p First)|discriminate].
- cbn[rejection_check];destruct(Yd96 p)eqn:First;[intros _;exact(Yd97 p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply YeqP;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _*option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _&&_)%bool eqn:G.
+apply andb_true_iff in G as(Name&Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply YeqS;now apply IH|discriminate Args].
+destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(YeqO _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.
Definition YeqU(op:word 64):=match Yge op dispatcher with|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma YeqV {F}(s t:state 64 F)op r:YeqU op=true ->Ya s(strlit "op")op ->code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yj t=Yj s.
Proof.
intros Check Arg C Zero Run;unfold YeqU in Check;destruct(Yge op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(YlD _ _ _ R s Arg)as(_&Eq&_);rewrite Eq in Run.
pose proof(YeqT 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End Qb4N.
Module Qb4O.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qff QfX Qak QbD Qaq Qac QeU Qaj Qmn Qnb Qk1.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qbc Qau Q26 QqO Qakg Qyl.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yew x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:mapped start ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcR root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbK k 7 f((proj1(forallb_forall _ _))Ks f(YCs f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9D x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9C(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9B(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdeP x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdeQ(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdeR(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Lemma YeqW(leaf:prog 64->bool)fuel:mapped start ->YH ev -> (forall p,leaf p=true ->Yej root start P p) ->forall p,Ye8(fun q=>leaf q||Yeh(effect_function YcP fuel)q) (YF0(effect_function YcP fuel))p=true ->Yej root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdeS x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(YdC5 root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(YrM q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(YpZ root start P T YcP(indexed_stack_writer M Fr)M fuel site f args Write Here).
Qed.
End Regions.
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
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak Qaq QaU QbK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau QqO Qyl QRj QoC Qa3 Qb4O QlW QgS QeY.
Lemma YeqX {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:YsM f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yew z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Ix).
set(cont:=set_var(strlit "masked")v(set_locals(locals s)z)).
assert(At:YyB s cont(strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(Y16 s cont(strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(Yxl(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Mem;left;rewrite Yo by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qb4P.
Module QAU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ QaU Qej.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau QqO QRj QoC Qa3 QAf Qej Qb4O Qb4P Qbc QM2.
Fixpoint leading_pops(p:prog 64):N:=match p with DecCall _ _ f _ q=>match YsM f with Some cost=>cost+leading_pops q|None=>0 end|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0|Dec _ _ _ q=>leading_pops q|_=>0 end.
Lemma YeqY {F}(s:state 64 F)ev:Yg8 s ev ->YcMj s ev.
Proof. intros(base&h&cap&fp&top&_&H&C&Le&Sz&_);unfold YcMj,Ybn;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P(s:state 64 F):=Yew s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma YeqZ p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybn s ev 16<leading_pops p ->evaluate(p,s)=(r,t) ->Yah r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybn st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;pose proof(IHp en last o M Fr(YkH st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Tail Flow)as Out;match goal with|- P ?dst=>exact(YkH last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,st))as[o u]eqn:A in E;pose proof(YdD _(Yb3 3)a R st u o(proj1 M)A)as Same;pose proof(YI _ _ _ _ A M)as Mu;pose proof(YdeS st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A)Live)as Lu;assert(H:Ybn u ev 16=Ybn st ev 16)by(unfold Ybn,Yl;now rewrite(f_equal fst Same:memory u=memory st));destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YsM m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yah o ->P u).
{ exact(YeqX site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:YyB st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMn st cont m m0 l ev cost Price M Fr(proj1(proj1 Live)) (YeqY st ev(proj2(proj2(proj2(proj1 Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(YkH u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YI _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(YkH last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(YkH u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Flow))end.
Qed.
End Prefix.
End QAU.
Module Qb4Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QdM QZ Qaa QbK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdM Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QqO QjZ.
Lemma Yeqa {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width((V&C&B&Stack) &G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YNo a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yl in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YUn s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
Qed.
End Qb4Q.
Module Qb4R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qb9 Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam Qff QfX QeU Qbn.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadN QadP Qdu Qav Qb9.
Definition jump_body(conditional:bool):prog 64:=Yh(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>match frame_offset addr with Some w=>bool_decide(w=n2w 0) &&bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=YdB(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaF jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:Ye8(fun q=>jump_dest_write q||Yeh(effect_function YcP 2)q)(YF0(effect_function YcP 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(YfH(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with|-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with|-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W&D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _|- _=>unfold frame_offset in A;repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import QqO Qb4Q Qb4O.
Theorem Yeqb {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(YeqW _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(Yeqa x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr(YdJ x _ ev 0 Ev)_ Live E).
exact(YdC3 jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qb4R.
Module Qb4S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau Qa8 Q8z QtD Qg2 QTC Qbh Q7s QeY Qaje Qbu QakE Qakf Qbi Qds.
Lemma Yeqc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yn s hp ->Yn t hp ->YeZ s bs pl rows n bo arr tx log builder msg fence first -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->YeZ t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P((Rt&Cache&Idx) &Handles)Keys D B Keep.
pose proof Rt as(h&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
unfold Yn in H;rewrite Pin in H;injection H as<-.
split;[split;[apply(YXt s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YdeO s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j Off;unfold Y8;rewrite Keep;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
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
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QZ Qaa Qff QfX QaU QeU QbK Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QM2 Qbb Qa6.
Import Qy9.
Example calldata_end_checked:Yeh(effect_function YcP 2)YdCB=true.
Proof. vm_compute;reflexivity. Qed.
Import QqO Qb4S.
Theorem Yeqd {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YdC9,s)=(r,t) ->Yah r ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V&C&B&Stack) &Ix).
pose proof Ix as((G&_) &_).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdCA,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCC s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCE s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdV x u(w2n hp)32/\evaluate(YdCB,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCD x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCF x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yew u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(Yeqc s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold Yn;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(YrM YdCB u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdeS z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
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
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qff QfX Qac QeU Qbn.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6.
Import Qy9 QaZ QadR QadP QVu Qdu QmO.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=YdC9)then true else false.
Local Definition data_leaf p:=chosen_calldata p||Yeh(effect_function YcP 2)p.
Local Definition data_call:=YF0(effect_function YcP 2).
Lemma calldata_load_checked:Ye8 data_leaf data_call(Yh guestFn_op_calldataload)=true.
Proof.
cbn[Yh guestFn_op_calldataload body];apply YdCH;[vm_compute;reflexivity|apply YdCI].
- apply YdCG;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YdCJ,YdCH;[vm_compute;reflexivity|].
change(Ye8 data_leaf data_call YdC9=true);apply YdCG;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdC9,s)<>(None,t).
Proof.
intro E;unfold YdC9 in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YbUo _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUo _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya2 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUo _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(YapX p eq_refl u z3 E4)end.
Qed.
Import QqO Qb4T Qb4O.
Theorem Yeqe {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaZ r ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=Yh guestFn_op_calldataload)in*.
refine(YeqW prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(Yeqd x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good||contradiction.
Qed.
End Qb4U.
Module Qb4V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QadQ QadV Qb4R Qb4U QarO Qako QYo QqO.
Theorem Yeqf {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:YdCQ b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(Ydem s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(Ydej s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in*.
pose proof(YkH s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold YdCP in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(Ye1m en z(n2w 53)(strlit "op_calldataload")(Yh guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Yeqe entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkH en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye1m en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Yeqb false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkH en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye1m en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Yeqb true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkH en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb4V.
Module QmH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qak QaU QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QYo QqO QAU Qa3.
Definition Yeqg(p:prog 64):option(mlstring*list(exp 64)):=match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args)else None|_=>None end.
Lemma Yeqh p f args:Yeqg p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[Yeqg];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with|-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate]end|match goal with|-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition Yeqi(p:prog 64):N:=match Yeqg p with Some(f,_)=>match FLOOKUP Yi f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma Yeqj {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:Ybn en ev 16<Yeqi p ->mapped en ->YH ev ->Yew en ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,en)=(r,z) ->Yah r ->Yew z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold Yeqi in Short;destruct(Yeqg p)as[[f args]|]eqn:Shape;[apply Yeqh in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->Yew u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(YeqZ ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YkH en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YkH u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YkH u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count(p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>Yeqi p end.
Lemma Yeqk {F}p:forall(en z:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first,Ybn en ev 16<nested_operand_count p ->mapped en ->YH ev ->Yew en ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,en)=(r,z) ->Yah r ->Yew z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;try solve[eapply Yeqj;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr(YkH en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Tail Good)as Out.
eapply(YkH u);[reflexivity|exact Out].
Qed.
Definition YuL(op:word 64):N:=match Yge op dispatcher with Some(_,Some leaf)=>match Yeqg leaf with Some(f,_)=>match FLOOKUP Yi f with|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem Yeql {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:Ybn s ev 16<YuL op ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold YuL in Short.
destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(Yeqg leaf)as[[f args]|]eqn:Name;[apply Yeqh in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(Ydej s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=YaY s op)in*.
destruct(YlD _ _ _ Route en eq_refl)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->Yew u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases(Ybn s ev 16)(leading_pops p))as[Direct|Rest].
- exact(YeqZ ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YkH s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Direct Body).
- assert(Forward:Ybn s ev 16<nested_operand_count p)by lia;exact(Yeqk p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr(YkH s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YkH u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YkH u);[reflexivity|exact(Kept Good)].
Qed.
End QmH.
Module Qb4W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QAU QmH Qcn QRj QoC Qa3 QQ QG Qab Qbc Qaj QJ QT QN Qao QaU Qbd Qak Qaq QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya7 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,YsM f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,P s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Local Lemma Same(s t:state 64 F):Yj t=Yj s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)). Qed.
Lemma Yeqm p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybn s ev 16<leading_pops p ->evaluate(p,s)=(r,t) ->Yah r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybn st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;pose proof(IHp en last o M Fr(Same st en eq_refl Live)Short Tail Flow)as Out;match goal with|- P ?dst=>exact(Same last dst eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,st))as[o u]eqn:A in E;pose proof(YdD _(Yb3 3)a R st u o(proj1 M)A)as Eq;pose proof(YI _ _ _ _ A M)as Mu;pose proof(Data st u Eq Live)as Lu;assert(H:Ybn u ev 16=Ybn st ev 16)by(unfold Ybn,Yl;now rewrite(f_equal fst Eq:memory u=memory st));destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YsM m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yah o ->P u).
{ exact(Calls site st m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:YyB st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMn st cont m m0 l ev cost Price M Fr(proj1(Stack st Live)) (YeqY st ev(proj2(proj2(proj2(Stack st Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YI _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl(Kept Flow))end.
Qed.
Lemma Yeqn(en z:state 64 F)p r:Ybn en ev 16<Yeqi p ->mapped en ->YH ev ->P en ->evaluate(p,en)=(r,z) ->Yah r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold Yeqi in Short;destruct(Yeqg p)as[[f args]|]eqn:Shape;[apply Yeqh in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->P u)by(exact(Yeqm p entry u _ M Fr(Same en entry eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma Yeqo p:forall(en z:state 64 F)r,Ybn en ev 16<nested_operand_count p ->mapped en ->YH ev ->P en ->evaluate(p,en)=(r,z) ->Yah r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;try solve[eapply Yeqn;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u o Short M Fr(Same en entry eq_refl Live)Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem Yeqp(s t:state 64 F)op r:Ybn s ev 16<YuL op ->Ya s(strlit "op")op ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold YuL in Short.
destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(Yeqg leaf)as[[f args]|]eqn:Name;[apply Yeqh in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(YlD _ _ _ Route s Op)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code s=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->P u).
{ destruct(N.lt_ge_cases(Ybn s ev 16)(leading_pops p))as[Direct|Rest].
- exact(Yeqm p entry u _ M Fr(Same s entry eq_refl Live)Direct Body).
- assert(Forward:Ybn s ev 16<nested_operand_count p)by lia;exact(Yeqo p entry u _ Forward M Fr(Same s entry eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End Qb4W.
Module Qgp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak Qaq QaU QbK QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn Qdu Qau QRj Qa3 Qb4O QlW QgS Qb4W QLm QYY QQI QsB QmH.
Lemma Yeqq {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:YsM f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,YSd origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YSd origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(YEH site s origin ev rec M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Keys&Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(Yxl(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Mem;left;rewrite Yo by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
Definition Yss {F}(s:state 64 F)(op:word 8):=exists ev,YF s ev/\Ybn s ev 16<YuL(w2w op).
Theorem Yeqr {F}(s t:state 64 F)ev rec(op:word 8):Yss s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other&Active&Short)Fetch M Fr Low Gap St.
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
apply(Ye1e s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaY s(w2w op))in*.
refine(Yeqp ev rec(fun x=>YSd s x ev rec) (fun x H=>proj1 H) (fun x y=>Ye1X s x y ev rec)_ en z(w2w op)r Short eq_refl M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
intros site x;exact(Yeqq s site x ev rec).
Qed.
End Qgp.
Module Qb4X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QadV QarO QYo QqO Qb4V QarD QarJ.
Definition Yeqs b:=((b=?231)||(b=?232))||YdCP b.
Theorem Yeqt {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:Yeqs b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(Yeqf s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold YdCQ;now rewrite Old)Fetch M Fr Low Gap Live Call)].
apply(Ydej s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in*.
pose proof(YkH s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(Ye1m en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye0u entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkH en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye1m en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye1I entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkH en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb4X.
Module Qb4Y.
Import Base.
Import words.
Import QmH Qb4X Qwg Qbd.
Open Scope N_scope.
  Definition check_operands:list nat:= [4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition Yequ(b:N):bool:=if List.existsb(Nat.eqb(N.to_nat b))check_operands then(0<? YuL(n2w b)) ||Yeqs b|| (b=?71) || (b=?74)else Yeqs b||YdC0 b.
Example empty_operand_alphabet:forallb(fun i=>Yequ(N.of_nat i))YAT=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeqv(b:word 8):YuL(w2w b)=0 ->Yeqs(w2n b)=false ->YdC0(w2n b)=false ->w2n b=71 \/w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold Yequ in All;change(YuL(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _)in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold YAT;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb4Y.
Module Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QfG QaG QaH QJ Qaf Qa4 FrameIterationWork Qb6 QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qff Qao Qac QsQ QbT FrameIterationWork QaB QMp Qaj QeU.
Import Parameters.
Import Qcn QsB Q9N Q9O Qad Qae QQI Qxe Q9Z QEL.
Definition Ycr {F}(s:state 64 F):=exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya7 s ev rec.
Definition Yeqw(op:word 8):=Yxy YcP 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=YGK conditional) \/exists exchange,w2n op=YMy exchange.
Import Qam QYY QuN Qb4M Qb4N.
Definition YsF {F}(s:state 64 F)(op:word 8):= (YeqU(w2w op)=true/\eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0))) \/ (List.In(w2n op)YeqK/\exists owner msg flag,YeqB s owner msg flag).
Import Qgp.
Definition Yfd {F}(s:state 64 F)(op:word 8):=Yeqw op \/YsF s op \/Yss s op.
Import Qb4Y Qb4X QmH Qwg QCs QadV Qa3.
Theorem Yeqx {F}(s:state 64 F)(op:word 8)ev: ~Yfd s op ->YF s ev ->YuL(w2w op)<=Ybn s ev 16/\ (Ybn s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:YuL(w2w op)<=Ybn s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:YuL(w2w op)=0)by lia.
destruct(Yeqs(w2n op))eqn:E.
- unfold Yeqs,YdCP in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold Yeqw.
destruct E as[[A|A]|[[A|A]|A]].
+right;right;right;right;right;exists false;exact A.
+right;right;right;right;right;exists true;exact A.
+right;right;right;left;exact A.
+right;right;right;right;left;exists false;exact A.
+right;right;right;right;left;exists true;exact A.
- destruct(YdC0(w2n op))eqn:S.
+exfalso;apply No;left;unfold YdC0,YdBG in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold Yeqw;tauto.
+destruct(Yeqv op P E S)as[A|A];cbn;auto.
Qed.
Lemma Yeqy {F}(s t:state 64 F)ev rec(op:word 8):YsF s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(Ye1e s t ev rec(w2w op)Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:Yj z=Yj s).
{ destruct Check as[(Pop&Zero)|(Byte&owner&msg&flag&Static)].
- exact(YeqV(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YeqN(w2n op)(YaY s(w2w op))z owner msg flag r Byte eq_refl(proj1 M)Static Run Good)). }
apply(Ye1X s s z ev rec);[exact(f_equal(@Yx F)Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.
Theorem YGU {F}(a out:state 64 F)ev rec hp(op:word 8):Yfd a op ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 a ev rec ->Yn a hp ->w2n hp<=w2n Yy ->evaluate(Yz,a)=(None,out) ->Ya7 out ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\ forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional&Byte)|(exchange&Byte)]]]]]|[Early|Short]].
- destruct(Yeq1 a out ev rec(w2w op)3 Static Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- exact(Yeq3 a out ev rec hp(w2n op)Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(Ye1f a out ev rec(w2n op)Range Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(Yeq9 a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye1l conditional a out ev rec Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye1s exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- destruct(Yeqy a out ev rec op Early Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- destruct(Yeqr a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
Qed.
Theorem Yeqz {F}(s t:state 64 F)rv lower(G:state 64 F->Prop):let L:=fun u=>G u/\Ycr u in mapped s ->L s ->(forall x y,Yj y=Yj x ->G x ->G y) -> (forall x,G x ->exists hp,Yn x hp/\w2n hp<=w2n Yy) -> (forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yn x hp -> (forall k,List.In k Yjb ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) -> (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,Yj y=Yj x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya7(Yj y)ev rec);now rewrite E]]]]. }
apply(YdAy L G s t rv lower Lf Gf Start(proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(YbMz driver s x y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- destruct(Finish _ _ Site Done End Time(Lf _ _ Frame Before))as(R& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+intro On;destruct(Yfe _ On)as(w&Guard&Pos&_).
pose proof(Ycy x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(YaX x)pc)in*.
pose proof(Lf x a eq_refl Before)as La;destruct(YT9 a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(Yfd a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St). destruct(Heap a Ga)as(hp&H&Max).
assert(Lift:Ya7 out ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YGU a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S&K&W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qb5.
Module Q6I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QfG QaH QJ Qaf Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qac FrameIterationWork QaB.
Import Parameters.
Import QdE Qzp QrA Qgj QlE QaZ QfK Qex QNB Qnp Qam Qag Qcu QaU Qzw QjJ QcB Qkq Qbs Qae QaV.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yer0(s t:state 64 F):=reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Lemma Yer1(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YoT,s)=(None,t) ->Yer0 s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoT=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(YoT,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YNY _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition Yer2(s:state 64 F)lower:= (forall ep,evaluate(QdE.epilogue_call,s)=(None,ep) ->eval s(Ybb(strlit "ev")160)<>Some(ValWord(n2w 0)) -> ~(exists w,eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->lower<=clock ep ->Yer0 s ep) /\ (forall en res z,reached Ybo s Qcu.finish_body en ->Yah res ->evaluate(Qcu.finish_body,en)=(res,z) ->lower<=clock z ->Yer0 en z) /\ (forall h last exn,reached Ybo s YxM h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->evaluate(YxM,h)=(None,last) ->lower<=clock last ->Yer0 h last).
Theorem Yer3(s t:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->lower<=clock t ->Yer2 s lower ->Yer0 s t.
Proof.
intros M Owned Room Done Exec Cut(Rollback&Finish&Catch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,Yer0 x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached Ybo s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(YaP _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s YAg=Some(ValWord(n2w 1)))by(cbn[YAg Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybo s YHV s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If YAg YHV panLang.Skip)s YHV s);exact(branch_run _ _ _ _ _ On). }
change(evaluate(If YAg YHV panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(Ya2 _ _ _ _ Run)as(x&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya2 _ _ _ _ Rest)as(ep&Epi&Choice).
assert(E:G ep).
{ destruct(classic(eval s(Ybb(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep(YdCY s ep C Clean Epi)L).
- destruct(classic(exists w,eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w&Snap&Count)|Changes].
+exact(Transfer s ep(YdCn s ep w C Snap Count Epi)L).
+apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached Ybo s YWQ ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold YWQ in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep YlK)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run YlK YoT Ygg ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(Yer1 ep t(path_mapped _ _ _ _ M Path)Owned Room Choice)E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(YbMv _ _ _ _ _ _ _ _ Arm Choice)as(v&u& [= <-] &Invoke&Body& ->).
destruct(YdCX _ _ _ _(YJ _ _ C _ _ Invoke)Invoke Body)as(en&Here&Entry& [(rv&z&Ret&Exit)|(exn&z&Throw&h&last&Caught&H&Err&Hand&End)]).
+apply(Transfer z(YcU ep u(strlit "err2"))Exit).
exact(Pass en z(Finish en(Some(panSem.Return rv))z Here Logic.I Ret(Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+apply(Transfer last(YcU ep u(strlit "err2"))End).
apply(Pass h last(Catch h last exn Caught Err Hand(Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en(Some(Exception(strlit "EvmErr")exn))z Here eq_refl Throw(Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Q6I.
Module Qb4Z.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau Qa0 Qat Qfw Qae QaK QaT Qa8 QQ QT QJ QZ QaP Qb2 QkK Qel Qbi Qit QdB Qbl QbC Qdi Qeu Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QeG QQ Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qbl QbC Qdi Qa0 Qa8 Qqv Qln Qkx Qaz3 QeG QayD QkK Qel Qeu.
Theorem Yer4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:mapped s ->Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHs s bs tx msg fence first hp old fresh warm owns -> (forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s -> (forall parts records zones,YcW s hp dir parts records zones ->Yw3 dir records zones floor ->forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->w2n arr+128<=w2n(Yq ix) ->forall b len,YV ix b len ->forall a,YC b len a ->memory t a=memory s a) ->Ym6 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway) (Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybi s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(YhX s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(YhX s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }
pose proof(Yp7 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact(Ylx s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeM7 s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Cold;right;left.
unfold YC;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(YeM7 s t hp top index Ready Grow Dom Byte(fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem Yer5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:mapped s ->Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHs s bs tx msg fence first hp old fresh warm owns -> (forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s -> (forall parts records zones,YcW s hp dir parts records zones ->forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->forall a,YC b len a ->memory t a=memory s a) ->Ym6 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(Yer4 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm M Cat L Keep Stop Grow Accounts Key Dom Byte(fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem Yer6 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:mapped s ->Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHs s bs tx msg fence first hp old fresh warm owns -> (forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a) -> (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall parts records zones,YcW s hp dir parts records zones ->forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->forall b len,YV ix b len ->forall a,YC b len a ->memory t a=memory s a) ->Ym6 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(Yer5 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Pieces Ix).
unfold Yn;rewrite Keys;exact(proj1 Layout).
Qed.
End Qb4Z.
Module Qb4a.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb4Z QcB QVG Qaz3 QaK Qbi QdB Qel Qae QbO Qau Qb2 Qad QQ QeG QaP Qat Qbh Qbl Qa0 QaC Qao.
Open Scope N_scope.
Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:= (List.Forall2(YaV s bs)(block_rows++[YaJ])os/\ List.Forall2(YaV s tx)tx_rows fs/\List.Forall2(YaV s msg)message_access_rows warm).
Definition Yer7(a:word 64):= (exists os fs warm,bound os fs warm/\w2n bs+80<=w2n hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\Ydd s hp owns((os++fs)++warm) /\ YiJ bs tx msg((os++fs)++warm)a) \/ (exists parts records zones b len,YcW s hp dir parts records zones/\ YeK s hp dir parts records zones b len/\YC b len a) \/ (exists ix b len,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) /\ YaD s hp ix/\YV ix b len/\YC b len a).
Lemma Yer8 a:Yer7 a ->w2n a+8<=w2n hp.
Proof.
intros[(os&fs&ws&_&B&T&H&Group&Cell)|[(ps&rs&zs&b&len&D&P&C)|(ix&b&len&Name&R&S&C)]].
- destruct Cell as[C|[C|[C|(r&b&len&In&S&C)]]];unfold YC in C;try lia.
destruct(proj1 Group r In)as((Low&_&Str&Ready) &_).
pose proof(YcI _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(Yn1 _ _ _ _ _ _ D b len P);unfold YC in C;lia.
- pose proof(Ydo s hp ix b len R S);unfold YC in C;lia.
Qed.
Theorem Yer9(t:state 64 F)pl rows n bo arr log buf ws floor packet bytes top:mapped s ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yer7 a ->memory t a=memory s a) ->YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Group&Catalog)Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h&os&fs&warm&L).
assert(H:Yn s h)by exact(proj1 L).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
change(YHs s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
assert(W:forall os fs warm,bound os fs warm ->Ydd s hp owns((os++fs)++warm) ->forall a,YiJ bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat(split;[lia|]);exact(conj G C). }
split.
- destruct(YAq s bs tx msg fence first hp owns Group H)as(os' &fs' &w' &B&T&A&Gr' &Recover).
exact(Recover t top Stop Al Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(W _ _ _(conj B(conj T A))Gr')).
- refine(Yer5 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm M Catalog L _ Stop(proj1 Grow) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[B|[T|[Msg|(r&b&len&In&S&C)]]];apply(W _ _ _(conj Block(conj Tx Warm))Gr);unfold YiJ;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qb4a.
Module QvW.
Import Qdi Qbl.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa0 Qa8 Qat QbC Qdi QaK QaC Qbi Qbb.
Lemma YkW bs pl rows n bo arr tx log builder msg_fence first:YS bs pl rows n bo arr tx log builder msg_fence first(n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma YerA {F}(s:state 64 F)hp r(bs:word 64)base len:Ybi s hp r ->YV r base len ->YU(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base&Width&Wide&Rep)Seg Sep.
destruct(YcI s hp _ _ _ _ Rep Base Wide base len Seg)as(Low&Pos&_).
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma YerB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Ylx s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(YkW bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(YerA s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End QvW.
Module Qb4b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb4Z QcB QvW QVG QeG Qaz3 Qa8 QaP Qeu QdB QQ Qad QaQ Qae Qab Qao Qel QbO Qbi Qb2 QaK Qat.
Open Scope N_scope.
Theorem YerC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:mapped s ->YbE s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,lo<=w2n a ->w2n a+8<=w2n Yy ->memory t a=memory s a) ->YbE t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(G&Cat)Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp&old&fresh&warm&L).
change(YHs s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,Ydd s hp owns items ->forall a,YiJ bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YC in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(YerA s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base&_&Str&Live).
pose proof(YcI s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:Y7 s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(YAq s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yer4 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs D Floors b len Piece a C.
pose proof(Yn1 _ _ _ _ _ _ D b len Piece);destruct D as(_&_&_&_&_&Lists).
pose proof(Yvv s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold YC in C;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydo s hp ix b len Ready Seg).
apply Words;unfold YC in C;lia.
Qed.
End Qb4b.
Module Qb4c.
Import Base.
Import words.
Import string.
Import mlstring.
Import QeU Qff.
Open Scope N_scope.
Definition blob_effect f:=YcP f||bool_decide(f=strlit "calculate_blob_gas_price").
Example YerD:Yxy blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb4c.
Module Qq0.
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
Import QT QN QJ Q1t Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QuM QAp Qa9L.
Fixpoint primitive_evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>primitive_evm_error_free allow a&&primitive_evm_error_free allow b|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f|panLang.Call _ _ _=>false|DecCall _ _ f _ q=>allow f&&primitive_evm_error_free allow q|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr")) |panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true|_=>nonthrowing_loop_code p end.
Lemma Yk6 {F} allow: (forall f,allow f=true ->@YbOB F f) ->forall p,primitive_evm_error_free allow p=true ->@YEn F p.
Proof.
intros Env p;induction p;intro B;cbn[primitive_evm_error_free]in B.
all:try solve[intros s t err C;exact(YbO5(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply YbO8;auto|apply YbOA;auto|apply YbOG|apply YbOH].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbO7;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbO9;auto].
all:try solve[apply YbOF;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbOC;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YbOD;auto|apply YbOE;auto].
Qed.
Fixpoint primitive_evm_safe_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yi name with|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma YkE {F} fuel name:primitive_evm_safe_callee fuel name=true ->@YbOB F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[primitive_evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(Yk6 _(fun f=>IH f)b H).
Qed.
Import QxR.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)YsD=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YerE {F}:@YEn F YsD.
Proof. exact(Yk6 _(YkE 11)_ blob_cannot_raise_evm). Qed.
End Qq0.
Module QgH.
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
Import Qak QU QJ QT QN Qab QC7 Q4B QCl QdF Qbd QaF FrameIterationWork Qfo.
Local Opaque evaluate Yi.
Lemma YerF {F} root(start s z:state 64 F)op ret:op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(panSem.Return value),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(Y01 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YGY _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YlD _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(Y01 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(Y01 op)[](Yh(Yax op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YerG {F} kind f args(s t:state 64 F) :evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma YiG {F} root(start s t:state 64 F)op:code s=Yi ->reached root start Yz s ->eval s Yaq=Some(ValWord op) ->evaluate(Yz,s)=(None,t) ->reached root start dispatcher(YaY s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY|+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(YerG _ _ _ s t E). }
assert(Enter:QJ.entry_call s(strlit "op_dispatch")[Yaq]dispatcher(FEMPTY|+ (strlit "op",ValWord op))One).
{ exists[ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End QgH.
Module Qb4d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QxR QQ QG QN QT QJ.
Import Parameters.
Import QQI QLm Qff QsB Qb4c Qcn Qa2 Qq0 QgH QZ Qao Qaa Qac Qab Qak ProtectedGlobal QaG QaF FrameIterationWork Qbd Qau Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Definition YerH {F}(initial:state 64 F)lo:=forall en t rv,reached QG.entry_call initial YsD en ->evaluate(YsD,en)=(Some(panSem.Return rv),t) ->forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)YsD) (YSs++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YerI {F}(initial s t:state 64 F)ev rec lo:mapped initial ->reached QG.entry_call initial Yz s ->YerH initial lo ->lo<=scratchStart ->eval s Yaq=Some(ValWord(n2w 74)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye1d s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiG _ initial s t(n2w 74)(proj1 Ms)Site Fetch Call)as At.
set(P:=fun x=>Ye1b s x ev rec lo).
intros z r Run Good.
refine(Yd8r QG.entry_call initial P(fun x y D _ _=>Ye1c s x y ev rec lo D)blob_effect _ M 3(n2w 74) (YaY s(n2w 74))z r YerD eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args Check Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(YEH QG.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached QG.entry_call initial YsD en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YerE en u ex(proj1 Mx)Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(YSs++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _)blob_catalog_keys k I)as Checked.
exact(YbN k _(YbK k 10)_ Checked en u _(proj1 Mx)Body). }
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;apply W;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Key by(cbn;tauto);exact Ex|split;[rewrite Key by(cbn;tauto);exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Key by(cbn;tauto);exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Key by(cbn;tauto);auto.
+split;[intros k I;rewrite Key by(apply in_or_app;auto);exact(Kx k I)|].
intros a A Bnd;exact(eq_trans(W a A)(Wx a A Bnd)).
Qed.
End Qb4d.
Module Qb4e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB Q6I QaF FrameIterationWork Qao QQ QsB Qae Qbs Qab.
Open Scope N_scope.
Theorem YerJ {F}(a out:state 64 F)hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped a ->Yn a hp ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a -> (forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(Yhr a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_&_&Limit);pose proof(Before x W);apply Words;lia.
Qed.
Theorem YerK {F}(a out:state 64 F)hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped a ->Yn a hp ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(Yz,a)=(None,out) -> (forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YerJ;eassumption.
Qed.
End Qb4e.
Module RegisteredStackPhrase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb5 QcB Q6I QaF FrameIterationWork Qao QQ Qcn QsB Q9N Q9O QQI Qxe Q9Z Qad Qae Qbs QY Qaq QaC QZ Qab.
Import Qb4b Qb4d QG QJ Qac QaQ Qkq QaK Qb2.
Open Scope N_scope.
Import Qb4e QLm Qff QfX QeU Qaa Qbn Qaj.
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YerL(s:state 64 F):=reg s/\ Ya7 s ev rec/\ forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:Yj t=Yj s ->YerL s ->YerL t.
Proof.
intros Frame(R&St&W);split;[exact(Ygz s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(YiI s t ev rec);[exact(f_equal(@Yx F)Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem YerM stmt s t o fuel:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YerL s ->evaluate(stmt,s)=(o,t) ->YaZ o ->YerL t.
Proof.
intros Check M Fr Owned Room Before(R&St&W)Run Flow.
destruct(Yub stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1&Keys&Low).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YerJ s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Ptr Owned Room Before Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (fun p B=>Low p(N.le_trans _ _ _ B Max))R)as(R1&W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.
Module Qb4f.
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
Import Qa8 Qau QT Qhl Qab QaT QJ Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Open Scope N_scope.
Import Qxr.
  Definition YTh(lo:N)(prior:list table_instance):=forall p,Ygu prior p ->lo<=w2n p.
Lemma YerN lo:YTh lo[].
Proof. intros p(src&I&_);destruct I. Qed.
Lemma YerO lo prior fresh:YTh lo prior ->lo<=w2n(Yq fresh) ->YTh lo(fresh::prior).
Proof.
intros Fl Lo p(src&I&A&B);destruct I as[<-|I];[rewrite<-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.
  End Qb4f.
Module QzJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QaK QQ0 QQE.
Import QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI Qxr QaT QTx QDN QOm Qu3 QTH QFL QII QGU QjN QCF QRz Qng Qaz6 QTI QSC QR8 QMU Qj1 Qat Qaa Qbs.
Local Opaque Yi guestAst evaluate.
  Import QAI Qb4f.
  Definition Ysg {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbO/\ YQy x tx floor log kbuf address prior(w2n rn) /\ Yty x log(w2n rn)(Yw9 x tx address prior) /\ Yam x bs pl rows n bo arr tx log builder msg fence first/\YuM x tx log/\ Yu9 x bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,Ygu prior p ->exists q,List.In q L/\Yq q=p).
Lemma YV7 {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Ysg x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn&L&R);exists rn,prior,L;exact R. Qed.
Lemma YerP {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,Ysg x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn&prior&L&R);exists prior,rn,L;exact R. Qed.
  Definition Yke {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior,Ysg x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\YTh lo prior.
Lemma YerQ {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yke x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior&R&_);exact(YV7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.
Lemma YKk {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yj y=Yj x ->Ysg x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->Ysg y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn&L&N&Cap&D&T&R&O&E&Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YeKf x y _ _ _ _ _ _ _ Fr D).
- change(Yty(Yj y)log(w2n rn)(Yw9(Yj y)tx address prior));rewrite Fr;exact T.
- exact(YeXA x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(YeXT x y _ _ Fr O).
- exact(YeXU x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.
Theorem YerR {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Ysg x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysg y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn&L&N&Cap&D&T&R&O&E&Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Ydf x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(YeY1 x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry&Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(YeY2 x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydf x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeJG x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;apply Keep;unfold YC in Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- lia.
-- pose proof(Yjm x hp outer b n0 Tro Seg);lia.
-- pose proof(Yjm x hp r b n0(proj1(Rws r Ir))Seg);lia.
+intros i I C0 C16.
rewrite(YeY9 x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(YeY9 x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(YeY9 x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+exact(YeYA x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(YeYA x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(YeY9 x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeY9 x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeY9 x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yl in*;rewrite Keep;[exact Gc|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
Lemma YW4 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj y=Yj x ->Yke x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yke y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior&R&Fl);exists prior;exact(conj(YKk x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End QzJ.
Module Qzt.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB FrameIterationWork Qao Qbs Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QAI QaE Qas.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:= (fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End RollbackDispatch.
End Qzt.
Module Qb4g.
Import QaU Qbd Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB QaF FrameIterationWork Qao QQ Qcn QsB Qae Qbs QaC QZ Qab.
Import QJ QaK.
Open Scope N_scope.
Import Qaa.
Import RegisteredStackPhrase Qap Qaz Qf6 QaF.
Import Qag.
Import Ast.
Import QN QT Qhy.
Local Opaque evaluate Yi dispatcher guestAst.
Import Q7X QaE Qng Qas Qds.
Import asm.
Import panLang.
Import Qko QkC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qbd QaP Qao.
Import Qaa QZ Qex QaH QaF FrameIterationWork QJ Qab QaC.
Import Qbs QQ Qag ProtectedGlobal Qae Qds Qf6.
Import Qhy Qap Qaz QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qao Qow QL7 QN QaE Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qau QaC QaK Qag QQ.
Import QPR Qit QSM QaP QaT QDN QjN QCF QRz Qng QTH QU0 QII QGU QFL Qxr QdE Qat Qw8 Qaa Qbs QzJ Qzt Q7X.
Theorem YerS {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yke x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yke y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&R&Fl)Hf Kj Kl Kc Bf Af;exists prior;exact(conj(YerR x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.
Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P:= (fun x:state 64 F=>Yke x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YerT(s t:state 64 F)stmt r:P s ->evaluate(stmt,s)=(r,t) -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YerS s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live); [|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem YerU(s t:state 64 F)(op:word 64)ev rec:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->P z/\Ya7 z ev rec) ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in*.
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&_).
exact(YW4 z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
apply(YW4 u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(YerT entry u Yns _(YW4 z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Yns,entry)(proj1 Mz)_ _ _ Body);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End FlooredDispatch.
Theorem YerV {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbO ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQy e tx floor log kbuf address prior(w2n rn) ->Yty e log(w2n rn)(Yw9 e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yam e bs pl rows n bo arr tx log builder msg fence first ->YuM e tx log ->Yu9 e bs pl rows n bo arr tx log builder msg fence first L -> (forall p,Ygu prior p ->exists q,List.In q L/\Yq q=p) ->witer Qng.journal_guard journal_body e w ->Ysg w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(YebV e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After(conj Re(conj OH(YeXy e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,(List.filter(fun r=>bool_decide(Yau r=32))rws).
assert(Cc:w2n count<=YbO)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yl w(YhD log i)off=Yl e(YhD log i)off).
{ intros off O;unfold Yl;apply Keep;right;unfold YC;rewrite Yo by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yl in*;rewrite Keep;[exact Gc|left;unfold YC;rewrite Yo by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
  Theorem YerW {F}(mid ep:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped mid ->Yke mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(epilogue_call,mid)=(None,ep) ->Yke ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(YeYE mid ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- exact(YW4 mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(YW4 w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior&Rm&Fl);exists prior;split;[|exact Fl].
destruct(YKk mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YerV e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Qb4g.
Module Qb4h.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qa8 Ql5 QdB QtZ QqE QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Import Q8b QaK Qbi Qa8.
Lemma YerX {F}(s t:state 64 F)hp top tab segments records zones r q:YcW s hp tab segments records zones ->YuV segments records zones r ->Ybi t top q ->Yq q=Yq r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YuV(Yw6 segments hp top)records zones q.
Proof.
intros Dir Sep(Base&W&Wide&Live)Addr Origin.
pose proof Dir as(P&Name&Floor&Bounds&I& [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->Yw6 segments hp top b n)by(intros b n S;unfold Yw6;destruct(decide _);[left|];exact S).
assert(Old:forall p n,YV r p n ->YxO(Yw6 segments hp top)p n/\Ye9p records zones p n).
{ intros p n R;destruct(Sep p n R)as((b&len&S&L&H) &A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(YcI _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
assert(Header:b=Yq q/\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
destruct Lay as((F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _(or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold Yw6;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+intros ad A;destruct(Rows ad A)as(b' &n&S&L&U);specialize(Bounds b' n S);left;lia.
+intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qb4h.
Module Qb4i.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qa8 Qat QkK Qel Ql5 QdB Qiy QD2 Qag QQ QT QJ QU Qae Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Import Q8b QaK Qcw QEG Qb4h Qb3J QcN.
Theorem YerY {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (forall x,YcM key(Yau dst)x ->exists b n,YnU owns rows b n/\YC b n x) ->w2n key+Yau dst<=dimword 64 ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaR s hp dst ->Ydd s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuV segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Yw6 segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcW t top directory more records zones/\Yp1 hp segments records zones more records zones/\ YaR t top(YdP dst arrays) /\Ydd t top owns(YdP dst arrays::rows) /\ (forall r,List.In r(YdP dst arrays::rows) ->YuV more records zones r) /\ (forall b len a,YeK s hp directory segments records zones b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YnU owns rows b len ->YC b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeK s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydd s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCS s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Yn1 s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,YcM key(Yau dst)x ->exists b n,YnU protected rows b n/\YC b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YemP s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yw6 segments hp top).
assert(Shape:more=segments \/(more=Yqj segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yw6;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yp7 s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YerX s t hp top directory segments records zones dst(YdP dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4i.
Module Qb4j.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qau QaK QoL Qa8 Qbi Qat Qae QJ Qad Qab QQ QT QU QaP.
Open Scope N_scope.
Import QJw QcN QtM QsM QN0 QMn QrE QoK.
Import finite_map.
Import panLang.
Import Qau Qa8 Qat QkK Qel Ql5 QdB Qiy QD2 Qag QQ QT QJ QU Qae Qad Q8b QaK QEG Qb4h QcN Qb4i.
  Theorem YerZ {F}(s t:state 64 F)hp owns r rows key value ret:YaR s hp r ->Ydd s hp owns(r::rows) ->(forall q,List.In q rows ->Yq r<>Yq q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->YpU(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc5(table_arrays_at r))(table_stride r)key(Yau r) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (YdP r new=r \/w2n hp<=w2n(array_keys new)) /\YaR t stop(YdP r new) /\Ydd t stop owns(YdP r new::rows) /\ forall b n a,YnU owns rows b n ->YC b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yav(YnU owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YnU owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcI _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,YnU owns rows b n ->YC b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Yla s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End(proj1(YfK _ _)Full b n O)C). }
destruct(YpX s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (YdP r a=r \/w2n hp<=w2n(array_keys a)) /\ YaR t stop(YdP r a) /\Yav(YnU owns rows)(YdP r a)).
{ destruct(YeIc s t hp r key value ret Row H Ah Hi Q M T K V Run)as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(YrQ _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeX8 t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=YdP r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yma s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YCN;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
Local Abbreviation body:=(Yh guestFn_htab_set).
  Theorem Yera {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YpU(Yq dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst)) (Yc5(table_arrays_at dst))(table_stride dst)key(Yau dst) ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaR s hp dst ->Ydd s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuV segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Yw6 segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (YdP dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YcW t top directory more records zones/\Yp1 hp segments records zones more records zones/\ YaR t top(YdP dst arrays) /\Ydd t top owns(YdP dst arrays::rows) /\ (forall r,List.In r(YdP dst arrays::rows) ->YuV more records zones r) /\ (forall b len a,YeK s hp directory segments records zones b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YnU owns rows b len ->YC b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeK s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydd s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCS s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Yn1 s hp directory segments records zones Dir b len Piece)]. }
destruct(YerZ s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yw6 segments hp top).
assert(Shape:more=segments \/(more=Yqj segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yw6;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yp7 s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YerX s t hp top directory segments records zones dst(YdP dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4j.
Module Qb4k.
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
Import Qhk Qau Qat Qae QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK Qcy.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcN QMq Qb4j Qng QaE Qw8 QHl Qsj QmE Qpt Qab QoL.
  Definition Yerb {F}(x:state 64 F)log b len(extra:word 64->Prop):=exists hp items count,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals x)journal_key=Some(ValWord count) /\ Ydd x hp(fun c k=>(c=b/\k=len) \/ (c=log/\k=YP))items/\ List.NoDup(map Yq items) /\ (forall i tab,w2n i<w2n count ->Yl x(YhD log i)0=Word tab ->List.In tab(map Yq items)) /\ (forall t,extra t ->List.In t(map Yq items)).
Definition Yerc {F}(x:state 64 F)log b len:=Yerb x log b len(fun _=>False).
Lemma Yerd {F}(x y:state 64 F)hp owns items:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->Ydd x hp owns items ->Ydd y hp owns items.
Proof.
intros Mem Dom Byte(Rows&Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma x y hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma Yere {F}(x y:state 64 F)log b len extra:Yj y=Yj x ->Yerb x log b len extra ->Yerb y log b len extra.
Proof.
intros Same(h&items&count&P&A&L&N&Gr&ND&C&Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold Yn;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _(conj ND _)))))).
- exact(Yerd x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold Yl;rewrite Mem;exact C|exact Covered].
Qed.
Lemma Yerf {F}(s t:state 64 F)hp owns items tab key rv r:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ydd s hp owns items ->List.NoDup(map Yq items) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->List.In tab(map Yq items) ->Yq r=tab ->YaR s hp r ->YZU hp r key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key -> (evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/ (exists value,Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->exists stop items',Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ Ydd t stop owns items' /\map Yq items'=map Yq items/\ (forall b n a,owns b n ->YC b n a ->memory t a=memory s a) /\ FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q&Eq&I).
assert(q=r)by(apply(Ya9 s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre&post& ->);rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
pose proof(YwH s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(Yd3V s t hp owns pre r post Gr ND D B Writes(proj1(Yd4W s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G&W).
exists hp,(pre++r::post).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(YbN journal_key _(YbK journal_key 10)(Yh guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Del).
- assert(Ne:forall q,List.In q(pre++post) ->Yq r<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq pre)(map Yq post)(Yq r)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YCc s hp owns _(r::pre++post) (fun a=>proj2(middle_members pre post r a))Gr)as Group.
destruct(YerZ s t hp owns r(pre++post)key v rv Row Group Ne Bounds(YeJL hp r key J)H Al Lim M T K V SetRun)as(top&arrays&P&At&Span&Origin&Ready&Members&Keep).
exists top,(pre++YdP r arrays::post).
refine(conj P(conj At(conj(proj2 Span)(conj _(conj _(conj _ _)))))).
+exact(YCc t top owns _ _(fun a=>proj1(middle_members pre post(YdP r arrays)a))Members).
+rewrite !map_app;reflexivity.
+intros b n a O A;exact(Keep b n a(or_introl O)A).
+exact(YbN journal_key _(YbK journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)SetRun).
Qed.
Import Qaa.
Lemma Yerg {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:Yerb w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=YbO ->w2n(count-n2w 1)%w<w2n count ->Yl w(YhD log(count-n2w 1)%w)0=Word tab ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en ->Yn en hp ->Yq r=tab ->YaR en hp r ->YZU hp r key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->Yerb fin log b len extra/\forall a,YC b len a ->memory fin a=memory w a.
Proof.
intros(h&items&c&P&Al&Lim&N&Gr&ND&C&Covered)Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as<-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold Yn in E,H;rewrite H in E;injection E as<-.
assert(Ge:=Yerd w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(Yerf en fin hp _ items tab key rv r M H Al Lim Ge ND ltac:(intros base bytes[[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]]) (C _ _ Lt Tab)Addr Row J T K Run)as(top&items' &Ptr&A&Max&G&Eq&W&Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _(conj G(conj _ _)))))).
+rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+now rewrite Eq.
+split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B&U).
unfold Yl in*;rewrite(W log YP _(or_intror(conj eq_refl eq_refl)))in Slot.
*now rewrite Mem in Slot.
*unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.
Definition YJW {F}(x y:state 64 F)log:=forall b len extra,88<=w2n b ->24<=len ->(forall hp,Yn x hp ->w2n b+len<=w2n hp) ->Yerb x log b len extra ->Yerb y log b len extra/\forall a,YC b len a ->memory y a=memory x a.
Lemma pass_frame {F}(x y:state 64 F)log:Yj y=Yj x ->YJW x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(Yere x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.
Lemma Yerh {F}(x y z:state 64 F)log:Yj z=Yj y ->YJW x y log ->YJW x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr&W).
split;[exact(Yere y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qb4k.
Module Qb4l.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB QaF FrameIterationWork Qao QQ Qbs Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase Qap Qaz Qf6 QaF.
Import Ast.
Import QN QT Qhy.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qng Qas Qa2 Qex.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Definition YTW(op:word 64):bool:=match Yge op dispatcher with|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys|_=>false end.
Lemma YT2 {F}(s t:state 64 F)op:mapped s ->eval s Yaq=Some(ValWord op) ->YTW op=true ->evaluate(Yz,s)=(None,t) ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold YTW in Check;destruct(Yge op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(YlD _ _ _ R(YaY s op)eq_refl)as(_&Same&_);rewrite Same in Exec.
exact(YbN key _(YbK key 8)p(proj1(forallb_forall _ _)Check key In) (YaY s op)z r(proj1 M)Exec). }
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run).
- pose proof(YI _(YaY s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yj t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run)).
exact(YbN key _(YbK key 6)Yns ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
Lemma Yeri b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->YTW(n2w b)=true.
Proof.
intros[Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b[144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall(fun n=>YTW(n2w n))_)_ b In);vm_compute;reflexivity.
Qed.
End Qb4l.
Module Qb4m.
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
Import QN QT Qbb QfR Qae QaP QZ0 Qau Qa8 QJ Qab Qgb Qi7 Qh5 Qa6 Qao Qgn QdL Qrl Q6L Q8y QXJ Qg7 Qbh QaBb QaT Qeg QmM Qhl Qgv Qj7 Qh7 Qmk QaX.
Import ProtectedGlobal.
Import QbL QaM QaH Qfv Qo3 QsC Qfy QaY6 Qa0 Qbl Qfw Qb2 QbG QmV QasO QvB QkC Qoz Qc7 QbY Qhz Q9h QtJ Qa0a Q1e Qa0y Qhx Qhf QcP Qe9 QaR Qqm QaZp QiP QaY3 Qtb QPa QPO Q8v Qcu QaoC Qas.
Import FrameIterationWork Qa4.
Import QdB Ql5 QBR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yerj {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr region tx)tx)(old++fresh) ->exists r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq r)) /\Yau r=60/\w2n arr+128<=w2n(Yq r) /\ YaD s hp r/\Yav(YOe bs tx(old++fresh))r/\Yav(fun b len=>b=buf/\len=64)r/\ YuV segments records zones r.
Lemma Yerk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yj t=Yj s ->Yerj s bs pl rows n bo arr tx log builder buf segments records zones ->Yerj t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(Yerj(Yj t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qb4m.
Module Qb4n.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf Qag QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qcq QauI QcA Qb2.
Import Qb4m QlP.
  Theorem Yerl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) ->Yerj s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yerj t bs pl rows n bo arr tx log builder buf next records zones/\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq r)) /\ FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ YaD s hp r/\YaD t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&B&Y&ND&Gr&Bounds).
destruct(Index hp old fresh H B Y Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(extra:=fun b len=>YV r b len \/external b len).
assert(Extra:forall h,Yn s h ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P b len[Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold Yn in P;rewrite H in P;injection P as<-.
destruct Ready as(L&_&Wide&Content);exact(YhM s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) ->forall item,List.In item(xs++ys) ->Yav extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(YqU s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YU in*;tauto. }
assert(Orig:Ya3 s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(xs++ys) /\Yq q<>tab/\YV q b len) /\YC b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b&len&R&W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(Ye9l s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top&os&fs&P&Align&Hi&Bo&Tf&Full&Grow&Keep&_).
assert(SameName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(exact(Yap _ _(proj1 storage_allocation_keeps_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:YaD t top r).
{ pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yn in P';rewrite P in P';injection P' as<-.
destruct(YqU t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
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
End Qb4n.
Module Qb4o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau QbO Qa8 Qat Qae Qa0 Qdi QaT Qbl Qcq QJ Qab QT QpS QR1.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru ProtectedGlobal QOZ QaP.
Import QauQ QhV Qay Qbb QjQ Qab Qaud Qb4m.
  Theorem Yerm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya3 s bs pl rows n bo arr tx log builder ->Yerj s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yerj t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&Catalog).
pose proof(QhV.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Globals,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YC in Bound;lia.
- unfold YC in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YU,buf in*;unfold YC in Cell;lia. }
destruct(YeBI s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Ydo s hp r b len Ready Seg);unfold YC in Cell;right;lia.
Qed.
End Qb4o.
Module Qb4p.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qag QbY Qab Qbh Qau Qfw QbO Qa0 QdQ Qa8 Qat.
Import alignment.
Import QcP QbG QbC Qcq Qdi Qhp QcX.
Import alignment.
Import QcA Qb2 Qb4m.
Example witness_preserves_storage_index:forallb(Qag.entry_ok(Yag true)Yrx)(functions guestAst)=true/\keeps_key(Yag true)Yrx after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
  Lemma Yern {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya3 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->Yerj en bs pl rows n bo arr tx log builder buf segments records zones ->Yerj last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaV last bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaV last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yd6 last next owns(old++fresh)).
{ apply(Yyc en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydo en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbC;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yn in P;rewrite H in P;injection P as<-.
destruct(YqU last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Ydo en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qb4p.
Module Qb4q.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae QJ Qba Qdo QmM QG Qhl Qgv QY Qnk QjA Qj7 Qab Qh7 Ql0 Qnx Qoi Qoj QnE Qat Qd6 Qpc QjC QZG QZg Q5q QmQ Qc8 QaY6 QaT QeK Qa0 Qce Qbl QaY8 Qag Qfw Qe6 QOZ Qau Qa8 Qb2 QoL Qaua Qbb QfR Qac QzR QauY QauZ QatI QaM QasO.
Import Qfk ProtectedGlobal.
Import Qao Qa6 Qgb QvB QkC Qoz Qc7 QbY Qmk Qrl Quz Qhz Q9h QtJ Qa0a Q1e Qa0y QUd QaX Qyr QaBb QbL QeF Qhx QjY QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
  Import QlP.
Definition Yero {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=exists hp ix,Yn s hp/\aligned 3 hp/\w2n h0<=w2n hp<=w2n Yy/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) /\Yau ix=60/\YaD s hp ix/\Yav(Yvf owns buf)ix/\Yq ix=Yq ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma Yerp {F} ref h0 buf owns(s t:state 64 F):Yj t=Yj s ->Yero ref h0 buf owns s ->Yero ref h0 buf owns t.
Proof.
intros E(hp&ix&H&A&Rg&G&W&R&Sep&Addr&Orig).
exists hp,ix;split;[change(Yn(Yj t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yq ix)));now rewrite E|split;[exact W|split;[change(YaD(Yj t)hp ix);now rewrite E|auto]]].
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
Lemma Yerq:forall s t rv,reached root start(Yh0 true)s ->Ya s(strlit "kb")buf ->Yero ref h0 buf owns s ->evaluate(Yh0 true,s)=(Some(panSem.Return rv),t) ->Yero ref h0 buf owns t/\Ycd owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp&r&H&A& (Lo&Max) &Name&Width&Ready&Apart&Addr&Prior).
destruct(YeBV true s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye0T true s en C Site)as(tab&key&val&Table&T&Kk&V).
rewrite(proj2(Yai _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as<-.
pose proof(YeBZ true s en buf C K Site)as Arg.
destruct(YpP Ybjp(Yh0 true)s en setter(w2n hp)setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YeM1 initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaD en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbJ _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YhM s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(Ye7t true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site a);unfold YC in Cell;unfold YU in Ap2;lia. }
assert(Bounds:forall b len,Yvf owns buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YeBa en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart Bounds BufAl ltac:(pose proof(w2n_lt h0);lia)T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away2&Rel&Words).
assert(Glob:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true)).
{ exact(Yap _ _(proj1 storage_allocation_keeps_index)(Yh0 true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(YdP r arrays);split;[change(Yn(Yj t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(YaD(Yj t)top(YdP r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yj t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(Ye7t true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site x);unfold YC in Cell;unfold YU in Ap2;lia.
Qed.
End Alloc.
End Qb4q.
Module Qb4r.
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
Import QN QT QaP Qad Qh5 Qeg QJ QmM Qhl Qgv QdN Qes QjA Qj7 Qab QnD Qh7 Ql0 Qnx Qoi Qoj QnE Qat Qd6 QaL Qpc QjC QZG QZg Q5q QmQ Qc8 QaY6 QaT QeK Qa0 Qce Qbl QaY8 Qfw Qe6 QOZ Qau Qa8 Qb2 QoL Qbb QfR QaZ QauY QauZ QatI QaM QasO.
Import Qfk ProtectedGlobal.
Import Qao Qa6 Qgb QvB QkC Qoz Qc7 QbY Qmk Qrl Qhz Q9h QtJ Qa0a Q1e Qa0y QUd QaX Qyr QaBb QbL QeF Qhx QjY QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QlP Qb4q Qa8 QdN.
  Definition Yerr(ai si:table_instance):=Yav(YV ai)si/\Yav(YV si)ai.
Lemma Yers {F}(s:state 64 F)hp r:YaD s hp r ->forall c k,YV r c k ->w2n c+k<=w2n hp.
Proof. intros(B&_&Wide&C)c k S;destruct(YhM s hp _ _ _ _ C B Wide c k S)as(_&_&Hi);exact Hi. Qed.
  Lemma Yert {F}(s:state 64 F)hp r:YaD s hp r ->forall c k,YV r c k -> (c=Yq r/\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_&_&_&C);destruct C as(_&_&_&_&_&Shape).
assert(Lay:exists pos cap',YdQ s(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))pos(Yau r)(table_stride r)cap' /\cap'=Yc5(table_arrays_at r)).
{ destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos&cap' & ((Hd&NE&OE) &K88&KN&_) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.
  Import Qc8 Qes QaL.
Lemma Yeru {F}(s:state 64 F)tab off v v':Yao s tab off v ->Yao s tab off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma Yerv(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.
  Lemma Yerw {F}(s:state 64 F)stop tab size stride segs hp r:YAM s stop tab size stride segs ->YaD s hp r ->Yq r=tab ->forall c k,YV r c k ->w2n tab<=w2n c/\w2n c+k<=w2n stop.
Proof.
intros(ks&ns&ord&half&L&Hd&_&_&_&_&_&End&_)(B&W&Wide&C)Addr.
destruct C as(_&_&_&_&EndR&Shape).
assert(LH:exists pos next,YdQ s(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))pos(Yau r)(table_stride r)(Yc5(table_arrays_at r)) /\ Ydj s(Yq r)(n2w 0)next(Yc5(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay&Hr&_)|(pos&next& ((Lay&Hr) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos&next&Lr&Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88&NO&OL) &K88&KN&_&_&_&S8&S32&S40&_&S48).
pose proof Lr as((H88' &NO' &OL') &K88' &KN' &_&_&_&S8' &S32' &S40' &_&S48').
pose proof(Yeru s tab 32 _ _ S32 S32')as Ek.
pose proof(Yeru s tab 40 _ _ S40 S40')as En.
pose proof(Yeru s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_&C80).
destruct(Hr 80(n2w(Yc5(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_&C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt Yy);pose proof(w2n_lt stop).
assert(Ec:2*half=Yc5(table_arrays_at r)).
{ change((2*half)mod dimword 64=Yc5(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(Yeru s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply Yerv;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.
Import Qfw Qb2.
Example Yerx:Yag false=strlit "bal_idx_accts" /\Yag true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Yery {F}(s:state 64 F)lo buf ai si ha hs:initialized_builder_tables s lo buf builder_rows ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ai)) ->YaD s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq si)) ->YaD s hs si ->Yerr ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct Yerx as(Na&Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1&_&_&_&stop2&G2&_&E2&stop3&G3&_&E3&_).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(Yerw s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(Yerw s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_&HiA);destruct(SpS c k Sc)as(LoS&_);unfold YU;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS&_);destruct(SpA c k Sc)as(_&HiA);unfold YU;lia.
Qed.
End Qb4r.
Module Qb4s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qa0 Qdi QaT Qbl QJ Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP Qb2.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QXj QatG QatI QoL QatJ QauY QauZ Qe6 QkC QjA Qaub QauQ QdB QD2 QUf QjQ QlP Qb4r Qfw Qb2.
  Definition builder_indices_apart {F}(s:state 64 F):=forall ai si ha hs,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ai)) ->YaD s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq si)) ->YaD s hs si ->Yerr ai si.
Lemma Yerz {F}(s:state 64 F)lo buf:initialized_builder_tables s lo buf builder_rows ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(Yery s lo buf ai si ha hs Init). Qed.
      End Qb4s.
Module Qb4t.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfc Qbl Qce QeK QaT Qc8.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdn Qhf QbY Qab Qay Qbh Qau Qfw Qe6 QbO Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF Qcq Qdi QcA QatJ Qb2.
Import QjQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau QbO Qa8 Qat Qae QcP QbG Qa0 Qbh Qdi QaT Qbl Qcq QZ QQ QJ Qab QU Qad QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru ProtectedGlobal QOZ QaP.
Import QauQ Qb2 QjQ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau QbO Qa8 Qat Qae QcP QbG Qa0 Qbh Qdi QaT Qbl Qcq QZ QQ QJ Qab QU Qad QT QN QpS.
Open Scope N_scope.
Import alignment.
Import Qaru ProtectedGlobal QOZ QaP.
Import QauQ Qb2 Qay Qbb QjQ Qab.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfc Qbl Qce QeK QaT Qc8.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdn Qhf QbY Qab Qay Qbh Qau Qfw Qe6 QbO Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF Qcq Qdi Qay.
Import alignment.
Import QdB QcA QjQ QWZ Qaue.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfc Qbl Qce QeK QaT Qc8.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdn Qhf QbY Qab Qay Qbh Qau Qfw Qe6 QbO Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF Qcq Qdi QcX.
Import alignment.
Import Qb2 QmV.
Import Qb4m QjQ Qaud Qaue Qwq Qb4n Qb4o Qb4p.
Import Qb4s QayD Qcy QcA QbO QWZ Qbb.
  Definition Yes0 {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=Yrr s bs pl rows n bo arr tx log builder buf segments records zones/\ Yerj s bs pl rows n bo arr tx log builder buf segments records zones/\ builder_indices_apart s.
  Lemma Yes1 {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Ya3 s bs pl rows n bo arr tx log builder ->Yes0 s bs pl rows n bo arr tx log builder buf segments records zones ->exists hp ai si,Yn s hp/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ai)) /\YaD s hp ai/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq si)) /\YaD s hp si/\ (forall b len,YV ai b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\ (forall b len,YV si b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\ Yav(fun b len=>b=buf/\len=64)ai/\Yav(fun b len=>b=buf/\len=64)si/\ w2n arr+128<=w2n(Yq ai) /\w2n arr+128<=w2n(Yq si).
Proof.
intros(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds)(Ia&Is&_).
destruct(Ia hp old fresh H B T Gr)as(ai&Na&Wa&Oa&Ra&Pa&Ka&_).
destruct(Is hp old fresh H B T Gr)as(si&Ns&Ws&Os&Rs&Ps&Ks&_).
assert(Span:forall r,YaD s hp r ->Yav(YOe bs tx(old++fresh))r ->forall b len,YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(Ydo s hp r b len R Seg)as(L&E).
pose proof R as(Lo&_).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold YU in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.
  Lemma Yes2 {F}(s t:state 64 F)ai si ha hs ha' hs':builder_indices_apart s ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ai)) ->YaD s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq si)) ->YaD s hs si ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaD t ha' ai ->YaD t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:Yq ai'=Yq ai)by congruence.
assert(Es:Yq si'=Yq si)by congruence.
rewrite(Ya9 t ha2 ha' ai' ai(YaQ _ _ _ Ra2)(YaQ _ _ _ Ra')Ea).
rewrite(Ya9 t hs2 hs' si' si(YaQ _ _ _ Rs2)(YaQ _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
Lemma Yes3 {F}(s t:state 64 F):Yj t=Yj s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yq ai)))in Ga.
change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yq si)))in Gs.
change(YaD(Yj t)ha ai)in Ra;change(YaD(Yj t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
  Lemma Yes4 {F}(s t:state 64 F)hp r:YaD s hp r ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->YaD t hp r.
Proof. intros R D B K;exact(YeM7 s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma Yes5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yj t=Yj s ->Yes0 s bs pl rows n bo arr tx log builder buf segments records zones ->Yes0 t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia&Is&Ap);split;[exact(YeBh s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(Yerk s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(Yes3 s t E Ap)].
Qed.
Theorem Yes6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya3 s bs pl rows n bo arr tx log builder ->Yes0 s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yes0 t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia&Is&Ap)Globals D Byte Around.
split;[exact(YeBg s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(Yerm s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(Yes1 s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))as(hp&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_&_&Oa&Os).
assert(K:forall r,w2n arr+128<=w2n(Yq r) ->YaD s hp r ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(Ydo s hp r b len R Seg);unfold YC in Cell;right;unfold buf0 in*;lia. }
exact(Yes2 s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals)ltac:(now rewrite Globals) (Yes4 s t hp ai Ra D Byte(K ai Oa Ra))(Yes4 s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma Yes7 {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya3 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->Yes0 en bs pl rows n bo arr tx log builder buf segments records zones ->Yes0 last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia&Is&Ap).
split;[exact(YeD1 en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(Yern en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(Yes1 en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))as(h&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_).
unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
assert(K:forall r,(forall b len,YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) ->forall b len a,YV r b len ->YC b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold YC in Cell;lia. }
exact(Yes2 en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks(Yes4 en last hp ai Ra D B(K ai Sa))(Yes4 en last hp si Rs D B(K si Ss))).
Qed.
Theorem Yes8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) ->Yes0 s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yes0 t bs pl rows n bo arr tx log builder buf next records zones/\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) /\ FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) /\ YaD s hp r/\YaD t top r) /\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq r)) /\ FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ YaD s hp r/\YaD t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia&Is&Ap)Ext Run.
destruct(YeBj s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)as(A& (h1&t1&ai&H1&T1&Ga&Ka&Ra&Ra')).
destruct(Yerl s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)as(S& (h2&t2&si&H2&T2&Gs&Ks&Rs&Rs')).
split;[split;[exact A|split;[exact S|exact(Yes2 s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem Yes9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) ->Yes0 s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yes0 t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@Yes8 F);try eassumption.
Qed.
Theorem YesA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) ->Yes0 s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yes0 t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(Yes9 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W].
Qed.
End Qb4t.
Module Qb4u.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qln Qel QdB Qau Qat Qa8 Qb2 Qcy QcA.
Open Scope N_scope.
Import Qo0.
  Definition YesB {F}(s:state 64 F)hp directory segments records zones ceiling:=Y7p s hp directory segments records zones ceiling/\ (forall item,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq item)) ->YaD s hp item ->forall b len,YV item b len ->w2n b+len<=ceiling).
Lemma YesC {F}(s:state 64 F)hp directory segments records zones ceiling:YcW s hp directory segments records zones ->w2n hp<=ceiling ->YesB s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(YeDR s hp directory segments records zones ceiling Dir Bound)|].
intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(YhM _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.
Lemma YesD {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:YcW s hp directory segments records zones ->YesB s hp directory segments records zones ceiling -> (forall b len,YeK s hp directory segments records zones b len ->forall a,YC b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaD s hp index ->YaD t top index ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq sindex)) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaD s hp sindex ->YaD t top sindex ->YesB t top directory more records zones ceiling.
Proof.
intros Dir(Reads&SReads)Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(YeDS s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:Yq item=Yq sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(Ya9 t top top item sindex(YaQ t top item Ready)(YaQ t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qb4u.
Module Qb4v.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF QbC Qcq QhV Qay.
Import alignment.
Import QdB Qb4t.
  Theorem YesE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->Yes0 s bs pl rows n bo arr tx log builder keybuf segments records zones -> (forall b len,segments b len ->next b len) ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Yes0 t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp&old&fresh&_&_&_&BsFit&TxFit&Bs&Ts&Block&Tx&_&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcM addr(record_key_size row)a ->exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\YC b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Yes0 en bs pl rows n bo arr tx log builder keybuf segments records zones)by(exact(Yes5 s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(Yes5 fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(YesA en fin bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv keybuf segments next records zones Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
End Qb4v.
