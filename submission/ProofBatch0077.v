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
Module Qb3V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaL Qbi Qhl QrW Qar Qau Qa0 QbM Qcv QZ Qa7 Qaa QaT QU QbA QaP.
Import lemmas.
Import Qbi QrW Qbk.
Import Qay1.
Import pan_commonProps.
Theorem YemR {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret peer j kept prior:YZ s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->List.nth_error tx_rows j=Some peer ->(if in_block then True else row<>peer) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->Yj s tx(record_offset peer)=Word(Yq kept) ->Ybj s prior kept ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall b len a,YV kept b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Index Different Slot Field Kept M T K V Run.
destruct(Ybo s tx _ fresh peer Tx(List.nth_error_In _ _ Index))as(xs&q&ys&Eq& (_&Sl) &_&Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(Ya8 s hp prior q kept(proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\Yq target=dst/\table_stride target=record_stride row).
{ destruct in_block.
- destruct(Ybo s bs _ old row Block Member)as(pre&target&post&Eq0& (_&Cell) &_&Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq0;apply in_elt|auto].
- destruct(Ybo s tx _ fresh row Tx Member)as(pre&target&post&Eq0& (_&Cell) &_&Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq0;apply in_elt|auto]. }
assert(Distinct:dst<>Yq q).
{ rewrite map_app in ND;apply NoDup_app_remove_r in ND.
destruct in_block.
- destruct(Ybo s bs _ old row Block Member)as(pre&target&post&Old& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as ->;rewrite Old,<-app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq target)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;rewrite Eq;apply in_elt.
- destruct(List.In_nth_error _ _ Member)as(i&I).
destruct(YEH _ _ _ i row Tx I)as(u&U& (_&Su) &_).
destruct(YEH _ _ _ j peer Tx Index)as(v&Vv& (_&Sv) &_).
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
destruct(YcF s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L&Len&Hi).
exact(Yk7 s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi(proj1(YfH _ _)(proj2 Gr target q It Iq Distinct)_ _ Seg)Cell).
Qed.
Import QZG Qcy.
Theorem YemS {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:YZ s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else row<>Ywo) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YRc s tx fence ->Yj t tx 16=Yj s tx 16 ->YRc t tx fence.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YWB s t tx fence Seed D B Field);intros item Cell Ready.
exact(YemR s t bs tx msg fence first owns in_block row dst key value ret Ywo 1%nat item fence R Member eq_refl Diff Slot Cell(YaQ s fence item Ready)M T K V Run).
Qed.
Theorem YemT {F}(s t:state 64 F)bs tx msg fence first owns:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->YRc s tx fence ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->YRc t tx fence.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own Seed D B Keep.
apply(YWB s t tx fence Seed D B).
- unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 s h fence q r Rq(YaQ s fence r Ready)).
change(Yj s tx 16=Word(Yq q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydn s fence r b len Ready Seg)as(L&H).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
End Qb3V.
Module QER.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat Qhl Qau QbM Qae QZ Qa7 Qaa QaT QaP.
Import lemmas.
Import Qv4.
Import pan_commonProps.
Import QZG Qb3V QGU Qdi Qbs.
Definition YvW {F}(s:state 64 F)tx fence:=storage_before s tx fence/\YRc s tx fence.
Lemma YemU {F}(s t:state 64 F)bs tx msg fence first owns:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->YvW s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->YvW t tx fence.
Proof.
intros R Own(S&A)D B G Keep;split.
- pose proof R as(h&os&fs&ws&_&_&_&H&_).
apply(YEh s t tx fence S D G);intros;apply Keep;lia.
- exact(YemT s t bs tx msg fence first owns R Own A D B Keep).
Qed.
Lemma YemV {F}(site route:state 64 F)ls tx msg bs fence first packet stop owns:storage_before site tx fence ->YeiA site bs tx fence ->YaV site bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->YvW route tx fence.
Proof.
intros S Cold Own Prefix Frame Room;pose proof Own as(h&os&fs&ws&_&_&_&_&_&MF&_).
destruct Frame as[H T A Span BG TG Dom Byte Keep].
refine(YemU site route bs tx msg fence first owns(YAe site bs tx msg fence first owns Own)Prefix(conj S(YemP site bs tx fence Cold))Dom Byte TG _).
intros a L Bound;apply Keep;lia.
Qed.
Lemma YemW {F}(s t:state 64 F)bs tx msg fence first owns h top:YZ s bs tx msg fence first owns ->YvW s tx fence ->table_heap_frame s t h top ->YvW t tx fence.
Proof.
intros(h0&os&fs&ws&Ptr&_&_&_&TxFit&MF&FF&FH&_) (Storage&Account) [H T A Span BG TG Dom Byte Keep].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- apply(YEh s t tx fence Storage Dom TG);intros;apply Keep;lia.
- apply(YWB s t tx fence Account Dom Byte).
+unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
+intros row Field Ready b len a Seg[Lo Hi];apply Keep;destruct(Ydn s fence row b len Ready Seg);lia.
Qed.
End QER.
Module QXa.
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
Import Qau QeJ Qar Qfq QaT Qa7 QT QJ QZ QaP Qeh Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq Qab QJ Qar.
Open Scope N_scope.
Import Qa7 QkZ QBq QVz Qath QxP Qf9 QdG QB2 Qhi.
Lemma YemX {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len: (forall p n,YU4 s hp tab size stride parts p n ->w2n p+n<=w2n b) ->Yon s hp tab size stride parts(fun _ p=>records p) ->Yon s hp tab size stride(YeYK parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdT s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->Ywa parts tab stride ks ns ord cap ->Ywa(YeYK parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(High:w2n ord+(cap+1)*8<=w2n b).
{ apply Ceiling;exists ks,ns,ord,pos,cap;split;[exact Layout|split;[exact End|split;[exact Min|split;[exact Installed|split;[exact Apart|right;right;right;auto]]]]]. }
destruct Layout as((Lo&Nodes&Order) &Keys&Rel&_);unfold YoF;repeat split;right;lia. }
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
Theorem YemY {F}(s:state 64 F)hp tab parts records zones fence bytes:YcV s hp tab parts records zones -> (forall p n,YeE s hp tab parts records zones p n ->w2n p+n<=w2n fence) -> (forall ad k p n,records ad ->zones ad k p n ->w2n p+n<=w2n fence) ->88<=w2n fence ->24<=bytes ->w2n fence+bytes<=w2n hp ->let more:=YeYK parts fence bytes in YcV s hp tab more records zones/\YcI more records zones fence bytes.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)Reads Zones Lo Wide End more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(YemX s hp tab 20 24 parts records fence bytes(fun p n P=>Reads p n(or_introl P))Index)|].
refine(Ye8K s s hp hp parts more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists fence,bytes;split;[right;auto|lia]|split].
+intros ad I;left;exact(Reads ad 40(or_intror(or_introl(conj I eq_refl)))).
+intros ad k p n I Z;left;exact(Zones ad k p n I Z).
Qed.
End QXa.
Module QIg.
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
Import Qau Qbh QeJ Qar Qfq Qae QaL QaC QaT Qa7 QT QJ QZ QaP Qbi QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT Qiq Qab QJ QaL Qar Qae.
Open Scope N_scope.
Import Qbi Qa7 QaQ QkZ QBq Qbv Qwj QeJ Qbh.
Lemma YemZ parts records zones p n q size:YcI parts records zones p n ->w2n p<=w2n q ->w2n q+size<=w2n p+n ->YcI parts records zones q size.
Proof.
intros((b&cap&Known&Lower&Upper) &Recs&Lists)L U.
split;[exists b,cap;split;[exact Known|lia]|split].
- intros ad I;destruct(Recs ad I);unfold YU in*;lia.
- intros ad k base len I R;destruct(Lists ad k base len I R);unfold YU in*;lia.
Qed.
Lemma YnM {F}(s:state 64 F)hp r b n:Ybj s hp r ->YV r b n ->w2n(Yq r)<=w2n b.
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_).
destruct Layout as((Lo&Nodes&Ord) &Keys&Rel&_);intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma YB4 {F}(s:state 64 F)msg warm:List.Forall2(YaU s msg)message_access_rows warm ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->forall r,List.In r warm ->w2n msg+176<=w2n(Yq r).
Proof.
intros W A B;inversion W as[|a r aa rs R Tail];subst.
inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yj s msg 152=Word(Yq r))in R;change(Yj s msg 160=Word(Yq q))in Q.
unfold Y8 in A,B;unfold Yj in R,Q;rewrite R in A,B;rewrite Q in B;cbn in A,B.
intros x[<-|[<-|[]]];lia.
Qed.
Theorem Yema {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:YZ s bs tx msg fence first owns ->Yn s hp ->YcI parts records zones fence(w2n hp-w2n fence) ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->YBO s hp parts records zones msg.
Proof.
intros(h&os&fs&ws&H&Al&High&Bs&Tx&Low&M&End&Bg&Tg&Rows&Tr&Warm&Gr&_)Ptr Slab A B.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
split;[apply(YemZ _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(YemZ _ _ _ _ _ _ _ Slab).
- pose proof(YB4 s msg ws Warm A B r I);pose proof(YnM s hp r p n Ready Seg);lia.
- destruct Ready as(Base&Width&Wide&Live);pose proof(YcF s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
End QIg.
Module QgI.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qau Qbv QBr QaQ QIg QbW Qbh Qar QaC QaL QaP.
Open Scope N_scope.
Definition YbG {F}(s:state 64 F)msg:Prop:=forall hp index,Yn s hp ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq index)) ->YaC s hp index ->forall b len,YV index b len ->YU b len msg 176/\forall warm r p k,List.Forall2(YaU s msg)message_access_rows warm ->List.In r warm ->Ybj s hp r ->YV r p k ->YU b len p k.
Theorem Yemb {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns:YFx s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->YZ s bs tx msg fence first owns ->w2n msg+176<=w2n(Y8(memory s)msg 152) ->w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->YbG s msg.
Proof.
intros(h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads) (_&_&_&_&_&_&_&_&_&Fence&_)A B hp index Ptr Nm Ri b len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(YB4 s msg warm Warm A B r In).
pose proof(YnM s _ r p k R Piece);lia.
Qed.
End QgI.
Module Qb3W.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qau QbW Qbh Qar QaC QaL QaP Qcv.
Open Scope N_scope.
Import QgI QTZ Qcy Qau Qcv.
Lemma Yemc {F}(s:state 64 F)msg hp h warm other r:List.Forall2(YaU s msg)message_access_rows warm ->List.Forall2(YaU s msg)message_access_rows other -> (forall q,List.In q warm ->Ybj s hp q) ->List.In r other ->Ybj s h r ->List.In r warm.
Proof.
intros B T R I Live;pose proof(in_map Yq other r I)as Item.
rewrite<-(Ye6w s msg _ _ T),(Ye6w s msg _ _ B)in Item.
apply in_map_iff in Item as(q&Eq&J).
assert(q=r)by(exact(Ya8 s hp h q r(R q J)Live Eq));now subst.
Qed.
Theorem Yemd {F}(s:state 64 F)msg hp index warm:FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq index)) ->YaC s hp index ->List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybj s hp r) -> (forall b k,YV index b k ->YU b k msg 176/\ forall r p n,List.In r warm ->YV r p n ->YU b k p n) ->YbG s msg.
Proof.
intros Name Ready Warm R Apart h ix H N I b k Seg.
assert(ix=index)by(apply(Ya8 s h hp ix index(YaQ s h ix I)(YaQ s hp index Ready));rewrite Name in N;now injection N).
subst ix;destruct(Apart b k Seg)as(M&W);split;[exact M|].
intros rs r p n B In Live S;exact(W r p n(Yemc s msg hp h warm rs r Warm B R In Live)S).
Qed.
End Qb3W.
Module Qb3X.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qau QbW Qbh QaC QaL QaP QdG.
Open Scope N_scope.
Import QgI Qau Qb3W Qa7 QaP Qbi.
Lemma Yeme {F}(s:state 64 F)(hp:word 64)top r q b k:YaC s top q ->Yq q=Yq r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YV q b k ->YV r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
assert(L:exists pos,YdT s(Yq q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yav q)(table_stride q)(Yc9(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Theorem Yemf {F}(s t:state 64 F)msg hp top old index warm:YbG s msg ->Yn s hp ->w2n msg+176<=w2n hp ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq old)) ->YaC s hp old ->FLOOKUP(globals t)(Yaf false)=Some(ValWord(Yq index)) ->YaC t top index ->Yq index=Yq old ->(index=old \/w2n hp<=w2n(array_keys(table_arrays_at index))) ->List.Forall2(YaU s msg)message_access_rows warm ->List.Forall2(YaU t msg)message_access_rows warm -> (forall r,List.In r warm ->Ybj s hp r) ->(forall r,List.In r warm ->Ybj t top r) ->YbG t msg.
Proof.
intros Before Ptr Limit Nm R Nt Rt Addr Origin Ws Wt Ready Now.
apply(Yemd t msg top index warm Nt Rt Wt Now).
intros b k Seg;destruct(Yeme t hp top old index b k Rt Addr Origin Seg)as[Old|New].
- destruct(Before hp old Ptr Nm R b k Old)as(M&Groups);split;[exact M|intros r p n I S;exact(Groups warm r p n Ws I(Ready r I)S)].
- split;[right;lia|intros r p n I S;right].
destruct(Ready r I)as(L&W&Wide&Live);destruct(YcF s hp _ _ _ _ Live L Wide p n S);lia.
Qed.
End Qb3X.
Module Qq9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbi QaQ Qfi QgI Qb3X Qau Qar Qbs Qae QbM Qbh Qwj Qdr Qeh Qks Qaa QQ QaL QbA Qad Qa7 QpU QbW QZ QaC Qde Qa0 Qbk QaT QaP.
Open Scope N_scope.
Theorem Yemg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top offset:offset<=168 ->offset<>152 ->offset<>160 ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbG s msg ->owns fence(w2n first-w2n fence) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbG t msg.
Proof.
intros OffBound NotAA NotAK M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Is Region H Stop Al Span G Dom Byte Keep.
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
destruct Tables as(h&os0&fs0&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YU b k msg 176 ->YA b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(YcF s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YU;lia|exact C]]. }
assert(BoEq:old=os0).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact B].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact T].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaU t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaU s msg row item ->YaU t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yo by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:Ydc t top owns((old++fresh)++ws0)).
{ apply(Yls s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
assert(Full:YZ t bs tx msg fence first owns).
{ exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by(cbn;tauto);assumption. }
assert(Dt:YcV t top dir parts records zones).
{ eapply(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a C;destruct(YnP s hp dir parts records zones Dir b k Piece)as(_&_&End).
destruct(proj1 Heat)as(Cover&Rows&Zones).
apply Keep;[destruct C;lia|refine(Away b k a _ C);exact(YCL s hp dir parts records zones msg 176(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rows Zones b k Piece)]. }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t top index).
{ apply(Move index Ready);intros b k a S C;pose proof(Ydn s hp index b k Ready S).
apply Keep;[destruct C;lia|exact(Away b k a(proj1(Is hp index H Name Ready b k S))C)]. }
assert(IName:FLOOKUP(globals t)(Yaf false)=Some(ValWord(Yq index)))by(rewrite G by(cbn;tauto);exact Name).
split;[|exact(Yemf s t msg hp top index index ws0 Is H ltac:(lia)Name Ready IName Ix eq_refl(or_introl eq_refl)Warm Wt(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))) ].
assert(HeatT:YBO t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split;[exact Wt|]].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))|].
exact(YeYe s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- eapply Yls;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Field&Slot)];[now left|right;exists i;split;[exact Field|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Before.
unfold YA;assert(i+8<=72)by(cbn in Field;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Packet HeatT).
Qed.
Theorem YHp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbG s msg ->owns fence(w2n first-w2n fence) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbG t msg.
Proof.
apply(Yemg s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top 48);lia.
Qed.
Lemma Yy2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->owns fence(w2n first-w2n fence) ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbG s msg ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbG t msg.
Proof.
intros M Mem G Dom Byte Owned(Scan&Ix).
pose proof(proj1 Scan)as(hp&old&fresh&warm&Ptr&Al&Max&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite G).
exact(YHp s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp M Scan Ix Owned Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)G)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qq9.
Module Qb3Y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qcb Qvt QCW Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QiG Qat QaN QHG Qw9 Qlj.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeXz bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\Ypz s bs bo arr).
End Stages.
End Qb3Y.
Module QYs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QcD QJ QN QT Qab Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QeW Qck Qat Qau Qdr Qfq Qa7 QaP Qev Qbx QYc Qaw6 QtL.
Theorem Yemh {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx:system_builder_geometry en bs tx arr buf floor ->YFl en bo arr oldidx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) -> (forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->Ypa t bo(w2n arr+128)[(56,arr);(64,idx)] ->Ye9u t pl rows n bs ->Ya2 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->YbR t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor] (h&key&l&owner&old&H&K&L&Cap&Low&Before&End&Gap&Out&Read)Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as<-;rewrite J in L;injection L as<-.
destruct Read as(B&_&Sponge&_&_&Apart&_);rewrite Bs in B;injection B as<-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YeEm t bs pl rows n bo arr tx log buf cell directory floor Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp&os&fs&Hp&_).
destruct(YeEk t bs pl rows n bo arr tx log buf hp Group Hp Sponge Apart)as(tab&R).
exists idx,hp,(YD bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End QYs.
Module Qb3Z.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa8 Qag QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qat Qau Qdr Qfq Qa7 QaP Qbx QtL Qew Qa8 Qag.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yemi k:=if bool_decide(k=strlit "bal_key_buf")then YhK else Ydu.
Example system_catalog_key_checks:forallb(fun k=>forallb(Qag.entry_ok k(Yemi k))(functions guestAst) &&keeps_key k(Yemi k)body) [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yemj {F}(en t:state 64 F)rv:code en=Yi ->evaluate(body,en)=(Some(panSem.Return rv),t) ->forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k.
Proof.
intros C Run k In;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k In)as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yap _ _ Closed(body,en)C Good _ _ Run).
Qed.
End Qb3Z.
Module QjQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb Qag QQ QJ QN QT Qab Qay QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qat Qcy Qau Qdr Qfq Qa7 QaP Qev QZ Qbx QtL Qgs QJ Qab Qae.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QfD QaQ QaC QbS Qlj Qg2 QSs QBr Qj2 Qok Q76 QwK Qb3Z Qbt QiG.
Lemma Yemk {F}(s:state 64 F)bs tx msg fence first bo arr owns:YZ s bs tx msg fence first owns ->owns bo(Ydk bo arr) ->Ypz s bs bo arr.
Proof.
intros(h&old&fresh&warm&H&A&Max&BL&TL&Fence&MH&End&Bs&Ts&Bind&Tr&W&Group&_)Own.
assert(Member:forall r,List.In r old ->List.In r((old++fresh)++warm))by(intros r I;apply in_or_app;left;apply in_or_app;now left).
intros hp xs B Ready.
assert(E:xs=old)by(exact(Ywf s hp h bs _ xs old B Bind(fun r I=>YaQ s hp r(Ready r I)) (fun r I=>proj1(proj1 Group r(Member r I))))).
subst xs;intros r I b len S;exact(proj2(proj1 Group r(Member r I))bo _ b len Own S).
Qed.
Lemma YdZ {F}(s:state 64 F)bs tx msg fence first(owns small:word 64->N->Prop): (forall b len,small b len ->owns b len) ->YZ s bs tx msg fence first owns ->YZ s bs tx msg fence first small.
Proof.
intros Sub(hp&old&fresh&warm&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Sub b len S)))].
intros r I;destruct(proj1 Gr r I)as(R&Away);split;[exact R|].
intros b len d size S Reg;exact(Away b len d size(Sub b len S)Reg).
Qed.
Lemma Yeml {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp:Yn s hp ->Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YFx s bs pl rows n bo arr tx log buf cell dir floor(w2n hp).
Proof.
intros H(top&parts&records&zones&old&fresh&index&T&D&B&Tr&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Fl&Bound&Regions&_).
unfold Yn in H,T;rewrite H in T;injection T as<-.
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeD2 s hp dir parts records zones _ D(N.le_refl _)).
Qed.
Definition Yemm:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"].
Example wrapper_key_checks:forallb(fun k=>keeps_key k(Yemi k)Ybe)Yemm=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yemn {F}(s t:state 64 F)packet bs pl rows n bo arr tx log buf ws dir floor msg fence first stop owns:mapped s ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->Ylp bo arr pl rows n bs(fun c=>c=ws)s ->system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns bo(Ydk bo arr) ->YZ t bs tx msg fence first(Yai owns packet stop) ->Ym1 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) -> (forall a,Ygt pl bo a ->memory t a=memory s a) ->Ylp bo arr pl rows n bs(fun c=>c=ws)t/\Ypz t bs bo arr.
Proof.
intros M Run(Out&All)Geo Sk J Cover Gap Tables Scan Keep.
pose proof(All ws eq_refl)as(Payload& (idx&Journal) &_).
pose proof(proj1 Payload)as Bs.
pose proof Tables as(hp&old&fresh&warm&H&A&Max&BsEnd&TxEnd&Fence&Msg&Top&Bt&_).
assert(Names:forall k,List.In k Yemm ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k I)as C.
apply Bool.andb_true_iff in C as(Closed&_).
exact(Yap _ _ Closed(Ybe,s) (proj1 M) ((proj1(forallb_forall _ _))wrapper_key_checks k I)_ _ Run). }
assert(Pay:Ye9u t pl rows n bs).
{ destruct Payload as(_&P&PE&R&RE&Row&Count);split;[exact Bt|].
repeat split;try assumption;unfold Yj;rewrite Keep by(unfold Ygt;cbn[List.In];tauto);assumption. }
assert(Fields:Ypa t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Journal as(h&key&j&owner&tab&_&_&_&_&_&_&_&_& (Bo&Bound&_&Fields) &_).
split;[rewrite(Yap _ _(proj1 block_output_name_checked) (Ybe,s)(proj1 M)eq_refl _ _ Run);exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact H|pose proof Geo as[_ _ _ Base _ High _];lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&Dom&Read);split;[exact Fit|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite Keep;[exact Read|]. unfold Ygt;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto. }
pose proof(Yqa t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdZ t bs tx msg fence first _ _(fun b len P=>match P with or_introl x=>or_introl(Cover b len x)|or_intror x=>or_intror x end)Tables))as Gr.
pose proof(YeFR s t bs pl rows n bo arr tx log buf ws dir floor idx idx(w2n hp)msg fence first Geo Journal Sk Bs J Names Fields Pay Gr(Yeml t bs pl rows n bo arr tx log buf ws dir floor packet _ hp H Scan))as Cat.
split;[split;[|intros c ->;exact Cat]|exact(Yemk t bs tx msg fence first bo arr _ Tables(or_introl Gap))].
apply(YO7 t bo arr pl rows n bs ws _ Cat).
unfold Yj;rewrite Keep by(unfold Ygt;cbn[List.In];tauto).
exact(YedO s bo arr _ Out).
Qed.
End QjQ.
Module Qb3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavJ QaX QaI Qbt QjL Qat Qbs Qdi QbS QaC Qvc QbW QZ QU Qab Qac QQ QJ.
Open Scope N_scope.
Import Qj2 QaQ Q7p QjV Qb3T.
Theorem Yemo {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->Ygy s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,let more:=Yai owns packet stop in let Inv:=fun u=>YZ u bs tx msg fence first more/\ Ym1 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in reached Ybe s Ycl en/\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\table_heap_frame s en packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en/\ (Inv mid ->Inv t/\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeDF s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(Y80 s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(Ygs mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr&Cat).
destruct(YemA post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G&C&Words).
split;[exact(Ygs last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
intros a End;change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qb3a.
Module Qb3b.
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
Import Qbt Qxh QjL Qd1 QoN Qt2 QDE QZF Qgm QaX QaN Qf1 Qba Qae Qbs QbW QjN QaI QZ QT2 QU Qad QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb3T QaQ Qj2 Qdi Qvc QbS.
Theorem Yemp {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:mapped s ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr ->YaV s bs tx msg fence first owns ->Ygy s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route last stop,reached Ybe s YdO route/\evaluate(YdO,route)=(Some(panSem.Return(ValWord packet)),last) /\ Yl t=Yl last/\Ya route(strlit "msg")msg/\Yj route msg 24=Word ptr/\ Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ table_heap_frame s route packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\YZ route bs tx msg fence first(Yai owns packet stop) /\ Ym1 route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(Yg9 _ _ _ _(proj1 YrR)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y60 _ _ _ _ _ Path)as Steps;change(follows_route Ypg YhF s YdO route)in Steps.
destruct(YRG s route YdO msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQE(strlit "out")YdO ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(Ykm _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YyV s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YMB s route YdO packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YA6 key(Reflected key In)s route YdO packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbJ _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
exact(Y80 s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End Qb3b.
Module QjA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG QY Qab QU Qbt Qw9 Qb3Y Qb3a QaC QaQ Qdi QbS QjL Qat QtL Qvc Qj2 QfD QaP Qbs Qae QJ Qay QZ QiG QaI Qg2 Qbx QaW Qa4 QQ Qac Qb3b QjV Qar QbW.
Open Scope N_scope.
Definition YiZ pl bo a:=Ygt pl bo a \/YA bo 72 a.
Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydk bo arr)).
Definition Yemq(s:state 64 F)msg ptr tx log buf dir floor fence first:=Ya s(strlit "msg")msg/\Ypy s msg/\Yj s msg 24=Word ptr/\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\ system_builder_geometry s bs tx arr buf floor/\ FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ YaV s bs tx msg fence first(regions tx log buf fence first) /\ Ygy s bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Definition wrapper_packet_origin p(en:state 64 F)msg packet:=exists site ls ret,let entry:=set_locals ls(dec_clock site)in reached QG.entry_call start YcO site/\ QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord packet)),ret) /\lower<=clock ret/\ Ya entry(strlit "msg")msg/\Yn entry packet/\reached Ybe entry p en.
Definition Yemr(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin Ycl en msg packet ->reached QG.entry_call start Ycl en ->evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Definition Yems(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin YdO route msg packet ->reached QG.entry_call start YdO route ->evaluate(YdO,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybe entry YdO route ->registered route ->registered last/\forall a,watch a ->memory last a=memory route a.
Theorem Yemt(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):let s:=set_locals ls(dec_clock site)in mapped start ->reached QG.entry_call start YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr -> (ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yn s packet -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ygy s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) -> (forall a,watch a ->w2n a+8<=w2n packet) -> (sourceBase<=w2n ptr ->Yemr s msg tx log buf dir floor fence first owns watch) ->Yems s msg tx log buf dir floor fence first owns watch ->exists stop,YZ ret bs tx msg fence first(Yai owns packet stop) /\ Ym1 ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\ forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process Create.
assert(Visit:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybe s p en ->wrapper_packet_origin p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(Yemp s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Layout&Keys&Init).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)End ltac:(lia)Msg Target Out Room Span Before Layout Keys To Init)as(Last&Keep).
destruct(Ygs last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr&Scan).
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yl ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(Yemo s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Cover Ms Named Region Cell Low Tables Cat Run)as(en&mid&frame&stop&To&Body&Msg&Room&Span&Layout&Keys&Init&Finish).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End&Keep).
destruct(Finish End)as((Returned&Scan) &Tail).
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.
End Wrapper.
End QjA.
Module Qb3c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab Qdu QWs Qao QJ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Import QcK QjA.
End Qb3c.
Module QSO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q2Y QbD Qdu Qaj Qac QQ QJ Qaq.
Open Scope N_scope.
Theorem Y1B {F} root(start:state 64 F) (P:state 64 F->Prop)leaf allow p:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->Yea root start P q) -> (forall site f args,allow f=true ->YN site f args ->YcQ root start P site f args) ->Ye9 leaf allow p=true ->Yea root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun s:state 64 F=>exists u,mapped u/\P u/\Yx s=Yx u/\memaddrs s=memaddrs u/\be s=be u).
assert(Get:forall s,Live s ->P s)by(intros s(u&Mu&Pu&E&D&B);exact(Move u s Mu E D B Pu)).
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:Yea root start Live p).
{ refine(YdBg root start Live _ leaf _ allow _ M p Check).
- intros x y E D B(u&Mu&Pu&H&A&O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros q Ok x r y At L Run Flow;apply(Pack y(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))).
exact(Leaves q Ok x r y At(Get x L)Run Flow).
- intros site f args Ok Here x body ls rt r y At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack y(YI _ _ _ _ Run(Mx:mapped(set_locals ls(dec_clock x))))).
exact(Calls site f args Ok Here x body ls rt r y At(Get x L)Enter Run Flow). }
intros x r y At Px Run Flow;apply Get;exact(Plan x r y At(Pack x(path_mapped _ _ _ _ M At)Px)Run Flow).
Qed.
End QSO.
Module Qb3d.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qbq.
Import Parameters SourceSemantics.
Import QhF Qa2 ProtectedGlobal Qbq.
Import Q6F Q7U QWH Qa6 Qgv QfC QtE QbJ Q9j Qbp Qmr Qa0b QxW Qnw QaO.
Definition Yemu(a1 a2:exp 64):prog 64:=panLang.Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")[a1;a2].
Definition Yemv g1 rest1 g2 er ea:prog 64:=If g1(Seq(Yemu(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))rest1) (If g2(Yemu(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea)).
Example after_tx_alloc_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 e2 sh3 e3 g1 rest1 g2 er ea st3a st3b eg ega,YQ3=Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1(Dec(strlit "t")sh2 e2(Dec(strlit "nfields")sh3 e3(Seq(Yemv g1 rest1 g2 er ea) (Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbD0)))))))) /\QaO.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "top")rest1=true/\arena_check decoder_arenas(panLang.Call mr(strlit "memzero")ma)=true/\arena_check decoder_arenas(Yemv g1 rest1 g2 er ea)=true/\call_global_check heap_key(enabled YbCx)(panLang.Call mr(strlit "memzero")ma)=true/\call_global_check heap_key(enabled YbCx)(Yemv g1 rest1 g2 er ea)=true.
Proof. do 21 eexists;split;[reflexivity|vm_compute;repeat split]. Qed.
Example rlp_decoder_shape:exists er ea sh e,YzL=Seq(If(Cmp asm.Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))(Raise er ea)panLang.Skip)(Dec(strlit "b0")sh e YbCz).
Proof. do 4 eexists;reflexivity. Qed.
Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_dec {F}mk target(u:state 64 F)k sh e b s:caller_path mk target u(Dec k sh e b)s ->mk(Dec k sh e b)=false ->exists v,eval s e=Some v/\caller_path mk target u b(set_var k v s).
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma YUh {F}mk target(u s:state 64 F):caller_path mk target u target s ->mk target=true ->u=s.
Proof. intros P Mk;inversion P;subst;congruence. Qed.
Lemma Yemw {F}(s t:state 64 F)a1 a2 st rm:mapped s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->evaluate(Yemu a1 a2,s)=(None,t) ->exists v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAr st rm v.
Proof.
intros M E1 E2 E;destruct(Ydga _ _ _ _ _ E)as(b&ls&rt&v&z& (vs&A&L&_) &Run& ->).
cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as<-.
rewrite(proj1 M)in L.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YaAt st rm b ls rt(dec_clock s)z v M L Run)].
Qed.
Lemma Yemx {F}(s t:state 64 F)src n g1 rest1 g2 er ea:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->QaO.framed(strlit "top")rest1=true ->evaluate(Yemv g1 rest1 g2 er ea,s)=(None,t) ->exists st rm v,FLOOKUP(locals t)(strlit "top")=Some v/\YaAr st rm v/\ ((st=src+n2w 1/\rm=n-n2w 1)%w \/(st=src/\rm=n)).
Proof.
intros M Ps Ls Fr E;unfold Yemv in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g1)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya1 _ _ _ _ E)as(u&C&R).
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
destruct(Yemw s u _ _ _ _ M E1 E2 C)as(v&Tv&Fv).
exists(src+n2w 1)%w,(n-n2w 1)%w,v;split;[rewrite(QaO.Ybf _ rest1 Fr _ _ _ R Logic.I);exact Tv|split;[exact Fv|left;split;reflexivity]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g2)as[[[w2]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w2=n2w 0))).
+destruct(Yemw s t(Var Local(strlit "p"))(Var Local(strlit "len"))src n M Ps Ls E)as(v&Tv&Fv).
exists src,n,v;split;[exact Tv|split;[exact Fv|right;split;reflexivity]].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s ea);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Example tx_alloc_keys:prefix_target(Yfu "tx")[strlit "p";strlit "len"]YzL=Some(DecCall(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YQ3).
Proof. reflexivity. Qed.
Example tx_alloc_heap:call_global_check heap_key(enabled YbCx)(before_mark(Yfu "tx")YzL)=true.
Proof. vm_compute;reflexivity. Qed.
Example slices_marked:Yfu "lst" YbD0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Yemy {F}(s:state 64 F)arr c lo hi lo' hi':Ysv s arr c lo hi ->lo'<=lo ->hi<=hi' ->Ysv s arr c lo' hi'.
Proof. intros D L H j J;destruct(D j J)as(p&m&Dd&A&B&C);exists p,m;split;[exact Dd|lia]. Qed.
Lemma guard_skip {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.
  End Qb3d.
Module Qb3e.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaB QaZ Qfy Q4B Qaa QQ Qaj QcY.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM Qgv QfC Qas QtE QbJ QnP Q9j Q1s Qbp Qmr QhC Qf1 QaO.
Import alignment.
Import list.
Import QaXY Qro QbJ.
Local Opaque evaluate.
Definition narrow(x:varname):bool:=existsb(fun n=>bool_decide(n=x))[strlit "v";strlit "w";strlit "data"].
Definition small(x:varname)(sh:shape):bool:=negb(narrow x) || (panProps.is_wf_shape_nil sh&& (size_of_shape sh<=? 24)).
Lemma Yemz:forallb(YcLz small)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yen0 {F} name sh e p(s t:state 64 F):evaluate(Dec name sh e p,s)=(None,t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(None,u) /\t=YcU s u name.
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
Lemma Yen1(ws:list(word_lab 64))addr m m':mem_stores addr ws ordinaryDomain m=Some m' ->forall a,w2n addr+8*list.LENGTH ws<=w2n a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m E a Above;cbn[mem_stores]in E.
- injection E as<-;reflexivity.
- unfold mem_store in E;destruct(classical_dec(pred_set.IN addr ordinaryDomain))as[inside|];[|discriminate].
destruct(YCt _ inside)as[_ room];change(w2n addr+8<=33806089704)in room.
cbn[list.LENGTH]in Above.
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8).
{ unfold word_add;rewrite w2n_n2w;change(w2n(byte.bytes_in_word:word 64))with 8;rewrite N.mod_small;[lia|change(w2n addr+8<18446744073709551616);lia]. }
rewrite(IH _ _ E a ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Lemma Yen2 {F}(s t:state 64 F)e value addr v:mapped s ->eval s e=Some(ValWord addr) ->eval s value=Some v ->evaluate(Store e value,s)=(None,t) ->globals t=globals s/\forall a,w2n addr+8*list.LENGTH(flatten v)<=w2n a ->memory t a=memory s a.
Proof.
intros M A V E;split;[exact(proj2(Ybl _ _ _ _ E))|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E.
cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection E as<-|discriminate];exact(Yen1 _ _ _ _ W).
Qed.
Lemma Y2z {F}(s t:state 64 F)e value:evaluate(Store e value,s)=(None,t) ->exists v,eval s value=Some v.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[a]| |]|];try discriminate E;destruct(eval s value)as[v|];[eauto|discriminate E].
Qed.
Definition Yen3 {F}(pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YsZ small s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaH t hp fp sp/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Lemma field_read {F} p:Ymo no_reads p=true ->@Yen3 F p.
Proof.
intros Q s t tx hp fp sp M W P O T Room E;pose proof(Ygj _(@YhD F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaH;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma Yen4{A}(l m:list A):list.LENGTH(l++m)=list.LENGTH l+list.LENGTH m.
Proof. induction l as[|x l IH];cbn[list.LENGTH app];[reflexivity|rewrite IH;lia]. Qed.
Lemma Yen5(vs:list(panSem.v 64))(x:panSem.v 64):In x vs ->list.LENGTH(flatten x)<=list.LENGTH(flatten(RStruct vs)).
Proof.
induction vs as[|y vs IH];intros I;[destruct I|];cbn[flatten list.MAP]in*;cbn[List.concat];rewrite Yen4.
destruct I as[<-|I];[lia|specialize(IH I);lia].
Qed.
Lemma Yen6 {F}(s:state 64 F)x(v:panSem.v 64):YsZ small s ->narrow x=true ->FLOOKUP(locals s)x=Some v ->list.LENGTH(flatten v)<=24.
Proof.
intros W N X;pose proof(W x v X)as Sm;unfold small in Sm;rewrite N in Sm;cbn[negb orb]in Sm.
apply andb_true_iff in Sm as(Wf&Sz);apply N.leb_le in Sz;rewrite(length_flatten_eq_size_of_shape v Wf);exact Sz.
Qed.
Lemma Yen7 {F} off x:off+192<=400 ->narrow x=true -> @Yen3 F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(Var Local x)).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y2z _ _ _ _ E)as(v&X);change(FLOOKUP(locals s)x=Some v)in X.
destruct(Yen2 s t _(Var Local x)(tx+n2w off)%w v M(Ybh _ _ _ _ T)X E)as(G&Keep).
pose proof(Yen6 s x v W Nx X)as Len.
split;[unfold YaH;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yo by lia;lia.
Qed.
Lemma Yen8 {F} off x i:off+192<=400 ->narrow x=true -> @Yen3 F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(RField i(Var Local x))).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y2z _ _ _ _ E)as(c&V).
pose proof V as V';cbn[eval]in V';destruct(FLOOKUP(locals s)x)as[d|]eqn:X;[|discriminate V'].
destruct d as[w0|vs|nm fl];try discriminate V'.
destruct(i<?list.LENGTH vs)eqn:Li in V';[injection V' as<-|discriminate V'].
apply N.ltb_lt in Li.
pose proof(Yen6 s x _ W Nx X)as Len.
assert(LL:N.of_nat(length vs)=list.LENGTH vs)by(clear;induction vs as[|y vs IH];cbn[length list.LENGTH];[reflexivity|rewrite<-IH;lia]).
assert(Ln:(N.to_nat i<length vs)%nat)by lia.
assert(Cl:list.LENGTH(flatten(EL i vs))<=24).
{ rewrite EL_nth by exact Li;pose proof(Yen5 vs _(nth_In vs ARB Ln))as Q;lia. }
destruct(Yen2 s t _ _(tx+n2w off)%w _ M(Ybh _ _ _ _ T)V E)as(G&Keep).
split;[unfold YaH;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yo by lia;lia.
Qed.
Lemma Yen9 {F} p q:QaO.framed tx_key p=true ->decls_good small p=true -> @Yen3 F p ->@Yen3 F q ->@Yen3 F(Seq p q).
Proof.
intros K D L R s t tx hp fp sp M W P O T Room E;destruct(Ya1 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M W P O T Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(QaO.Ybf _ _ K _ _ _ Part Logic.I);exact T).
pose proof(YcM7 small Yemz(p,s)(proj1 M)D W _ _ Part)as Wu.
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Wu Pu O Tu Room End)as(Pt&Ct).
split;[exact Pt|intros a L1 L2;rewrite(Ct a L1 L2);apply Cu;assumption].
Qed.
Lemma YenA {F} e p q:@Yen3 F p ->@Yen3 F q ->@Yen3 F(If e p q).
Proof.
intros L R s t tx hp fp sp M W P O T Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M W P O T Room E)|apply(R _ _ _ _ _ _ M W P O T Room E)].
Qed.
Lemma field_decl {F} key sh e p:key<>tx_key ->small key sh=true ->@Yen3 F p ->@Yen3 F(Dec key sh e p).
Proof.
intros Ne Sk IH s t tx hp fp sp M W P O T Room E;destruct(Yen0 _ _ _ _ _ _ E)as(v&u&_&Sh&Run& ->).
assert(Wv:YsZ small(set_var key v s))by(apply(YcM2 small _ key v W);rewrite<-Sh;exact Sk).
apply(IH(set_var key v s)u tx hp fp sp M Wv P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact Room|exact Run].
Qed.
Lemma YenB {F} key f args:@frame_call F f ->@Yen3 F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M W P O T Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a L1 L2;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Lemma YenC {F} key shape f args q:key<>tx_key ->small key shape=true ->@frame_call F f ->@Yen3 F q -> @Yen3 F(DecCall key shape f args q).
Proof.
intros Ne Sk Callee IH s t tx hp fp sp M W P O T Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Sh&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Wb:YsZ small bound)by(apply(YcM2 small _ key val W);rewrite Sh;exact Sk).
destruct(IH bound last tx hp fp sp Mm Wb Q O Tb Room Body)as(Pt&Clean).
split;[exact Pt|intros a L1 L2;change(memory last a=memory s a);rewrite(Clean a L1 L2);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Theorem YenD {F}:@Yen3 F(before_mark YbC9 YKq).
Proof.
cbv[YKq YbD0 YQ3 YbCy YbCz prefix_target Yfu YbC9 YzL Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply field_read;reflexivity|apply Yen7;[vm_compute;congruence|reflexivity]|apply Yen8;[vm_compute;congruence|reflexivity]|apply Yen9;[reflexivity|vm_compute;reflexivity| |]|apply YenA|apply field_decl;[discriminate|vm_compute;reflexivity|]|apply YenB;first[exact(@Ycpf F)|exact(@Ycpe F)|exact(@YbBO F)|exact(@Ycpg F)]|apply YenC;[discriminate|vm_compute;reflexivity|exact(@Ycph F)|]].
Qed.
End Qb3e.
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
Import extra.
Import Qxi QN QT QJ QQ Qak Qac Qab Qbm QdH Qb0l QaP Qad Qae Qlf Q7X Qd8 QaZ QU QaN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YenE {F}(s t:state 64 F)r:mapped s ->evaluate(YzX,s)=(r,t) ->YaZ r ->exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let mid:=set_var(strlit "daddr")val(set_locals(locals s)z)in child_run YzX s YbeT mid/\ evaluate(YbeT,mid)=(r,last) /\Yl t=Yl last.
Proof.
intros M E Flow;unfold YzX in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(YbeT,_))as[o last]eqn:Rest in E;injection E as<- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply continuation_run;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as<- <-;destruct(YcN s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.
Lemma YenF {F}(s t:state 64 F)r:mapped s ->evaluate(YbeT,s)=(r,t) ->YaZ r ->exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")YbeQ b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yl mid=Yl z/\ evaluate(YbeR,s)=(None,mid) /\evaluate(Yla,mid)=(r,t).
Proof.
intros M E Flow;unfold YbeT in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YbeR,s))as[o mid]eqn:C in E.
assert(Out:YaZ o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
pose proof C as Run;unfold YbeR in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")YbeQ b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];injection Run as<- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as<- <-;destruct(YcN s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Import Qac8 Qbb.
Theorem YenG {F}(s t:state 64 F)hp r:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YzX,s)=(r,t) ->YaZ r ->exists mid last,reached YzX s Yla mid/\Ya mid(strlit "daddr")hp/\ evaluate(Yla,mid)=(r,last) /\Yl t=Yl last/\ Yn mid(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\ memaddrs mid=memaddrs s/\be mid=be s/\YdS s mid(w2n hp)20.
Proof.
intros M H Max Eval Flow.
destruct(YenE s t r M Eval Flow)as(b&ls&rt&val&z&last&En&Alloc&Edge&Tail&End).
destruct(YeiZ s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
set(entry:=set_var(strlit "daddr")(ValWord hp)(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Me.
destruct(YenF entry last r Me Tail Flow)as(p&loc&sh&v&fin&mid&Call&Copy&Fr&Copied&Rest).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Call as(vs&A&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
pose proof(YOk(set_locals loc(dec_clock entry))fin _(proj1 Me)Copy)as G.
assert(Gl:globals mid=globals z)by(exact(eq_trans(f_equal(@globals _ _)Fr)G)).
pose proof(evaluate_invariants _ _ _ _ Copy)as(D&_&B&_).
assert(Reached:reached YzX s Yla mid)by(eapply reached_child;[exact Path|exact(seq_right_run _ _ _ _ Copied)]).
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Dst:Ya entry(strlit "daddr")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Named:Ya mid(strlit "daddr")hp)by(unfold Ya;rewrite(proj1(YyN _ _ _ _ Copied));exact Dst).
exists mid,last;split;[exact Reached|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yn;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[exact(eq_trans(f_equal(@memaddrs _ _)Fr)(eq_trans D Dom))|split;[exact(eq_trans(f_equal(@be _ _)Fr)(eq_trans B Byte))|]]].
destruct(Yd6U entry mid hp Me Dst ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copied)as(_&_&Around).
intros a Away;rewrite(Around a Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qb3f.
Module Qb3g.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbD QFR Qaj QJ Qaq QT QdM QQ Qab Qac QT2.
Fixpoint site_invariant_check(leaf:prog 64->bool)(callee:prog 64->funname->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b|If _ a b=>site_invariant_check leaf callee a&&site_invariant_check leaf callee b|While _ b=>ordinary_with_bytes b&&site_invariant_check leaf callee b|Dec _ _ _ b=>site_invariant_check leaf callee b|DecCall _ _ f _ b=>callee p f&&site_invariant_check leaf callee b|Call(Some(dst,None))f _=>local_destination dst&&callee p f|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Hypothesis leaves:forall p,leaf p=true ->Yea root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YN p f args ->YcQ root start P p f args.
Theorem YenH p:site_invariant_check leaf callee p=true ->Yea root start P p.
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
Theorem YenI {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow p:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->Yea root start P q) -> (forall site f args,allow site f=true ->YN site f args ->YcQ root start P site f args) ->site_invariant_check leaf allow p=true ->Yea root start P p.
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
assert(Run:Yea root start Live p).
{ refine(YenH root start Live Same _ _ _ _ p Check).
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
End Qb3g.
Module QCc.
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
Import Qhl QG QJ QT QN Qaz QfH Qbm Qdk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ylh field:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")(YnY field).
Definition YenJ field(q:prog 64):bool:=match q with|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "htab_set") &&YcNc field args|_=>false end.
Definition YenK q:=existsb(fun field=>YenJ field q)[Yti;block_reads;transaction_code;warm_addresses].
Lemma YenL q:YenK q=true ->exists field,q=Ylh field.
Proof.
intros Pass;apply existsb_exists in Pass as(field&_&P);exists field.
unfold YenJ in P;repeat match type of P with context[match ?v with _=>_ end]=>destruct v;try discriminate P end.
apply andb_true_iff in P as(Fn&Args);apply bool_decide_spec in Fn;apply YcNe in Args;subst;reflexivity.
Qed.
Lemma YSq {F} tab(s t:state 64 F)r:code s=Yi ->evaluate(Ylh tab,s)=(r,t) ->YaZ r ->exists p ls rt rv z,QJ.entry_call s(strlit "htab_set")(YnY tab)p ls rt/\ evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\t=set_locals(locals s)z.
Proof.
intros C E Flow.
assert(Norm:normal_or_return r).
{ destruct r as[[| | | |v|tag v|]|];try contradiction;try exact I.
change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjZ(Ylh tab,s)C ltac:(destruct tab;vm_compute;reflexivity)_ _ E v eq_refl). }
destruct(YbM _ _ _ _ _ E Norm)as(vs&p&ls&rt&rv&z&A&L&B& -> &End).
exists p,ls,rt,rv,z;split;[exists vs;split;[exact A|split;[exact L|exact(Ykw _ _ _ _ E)]]|auto].
Qed.
End QCc.
Module QCY.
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
Definition YsE {F}(s:state 64 F)(msg bs:word 64):=exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\ Yj s msg 24=Word ptr/\Yj s msg 32=Word ptr.
Lemma YenM {F}(s t:state 64 F)msg bs hp stop:YsE s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YsE t msg bs.
Proof.
intros(ptr&Lo&Hi&A&B)Frame Room;exists ptr;split;[exact Lo|split;[exact Hi|]].
unfold Yj in*;split;rewrite(table_older_words _ _ _ _ Frame);try assumption;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QCY.
Module Qb3h.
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
Import Qhl QU ProtectedGlobal Qbc.
Import Qbo Qli QbJ QDc Qbt Qc2 QCY Qhk QNP Qaam Qa9t Qav QZ.
Definition YZ8(q:prog 64):=match q with|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "recipient") && (bool_decide(name=strlit "is_account_alive") ||bool_decide(name=strlit "ext_code_of")) |_=>false end.
Definition YenN:=DecCall(strlit "vz")One(strlit "u256_is_zero")[Yd28] (Seq(If Yd2E Yd2D panLang.Skip)YHn).
Example recipient_reads_scoped:forallb(YaG YZ8 Yo7)(functions guestAst)=true/\ scoped_slot(strlit "recipient")YZ8 Yo7 YenN=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YenO {F}(en u:state 64 F)ev msg bs q f args:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->YsE en msg bs ->reached YaL en q u ->YN q f args ->YZ8 q=true ->exists ptr,Ya u(strlit "recipient")ptr/\sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs.
Proof.
intros C Ev D Link(ptr&Low&High&Target&Dest)Visit Here Mark.
rewrite dispatch_reads_message in Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- &_)|(p&t&First&Tail)];[contradiction|].
inversion First;subst;pose proof(Ye1 en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _|- _=>rewrite Read in E;injection E as<- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaT).
assert(Zero:forall w,eval s YMO=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal Y1D(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y1D)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJJ s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yj en msg 24=Word v)in T;rewrite Target in T;injection T as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0055.QNP.Yd2F _ _ _ _ _ _ _ _ Zero Here Tail)as(R1&_).
destruct(Ya4 _ _ _ _ R1)as[(<- &_)|(b&cur&Bind&R2)];[contradiction|].
inversion Bind;subst.
lazymatch goal with Sh:One=shape_of ?x,E:eval _ Yd2C=Some ?x|- _=>destruct(YfC x(eq_sym Sh))as(w& ->);destruct(YJJ s _ 32 w E)as(m&Word' &Cell)end.
unfold Ya in M,Word';rewrite M in Word';injection Word' as<-.
change(Yj en msg 32=Word w)in Cell;rewrite Dest in Cell;injection Cell as<-.
exists ptr;split;[|auto];unfold Ya.
rewrite(YbQi(strlit "recipient")YZ8 Yo7(proj1 recipient_reads_scoped)YenN(proj2 recipient_reads_scoped) (set_var(strlit "recipient")(ValWord ptr)s)u q C R2 Mark).
apply YaT.
Qed.
End Qb3h.
Module Qb3i.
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
Import Qyk QCc Qhl Qhk Qbw QU QG Qak.
Local Abbreviation addr:=(strlit "addr").
Definition read_mark q:=YenJ Qhl.Yti q||YenJ block_reads q.
Definition read_helpers:=map strlit["ext_code_of";"is_account_alive";"get_account";"get_account_optional";
"get_pre_state_account";"get_pre_state_account_optional";"record_pre_state_read";"account_has_storage";"account_deployable"].
Definition YenP f:=existsb(fun k=>bool_decide(k=f))read_helpers.
Definition YenQ f:=(Yo7 f||Ycul f) &&negb(YenP f).
Definition YenR(args:list(exp 64)):=match args with|[Var Local k]=>bool_decide(k=addr) |_=>false end.
Definition YenS f args:=YenQ f|| (YenP f&&YenR args).
Fixpoint read_path_check(p:prog 64) :=match p with|Dec name _ _ q=>negb(bool_decide(name=addr)) &&read_path_check q|Seq a b=>framed addr a&&read_path_check a&&read_path_check b|If _ a b=>read_path_check a&&read_path_check b|While _ b=>framed addr b&&read_path_check b|DecCall name _ f args q=>negb(bool_decide(name=addr)) &&YenS f args&&read_path_check q|Call(Some(_,Some _))_ _=>false|Call _ f args=>YenS f args|_=>true end.
Example read_helpers_closed:forallb(YaG read_mark YenQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YenT f:=match FLOOKUP Yi f with|Some([(key,One)],(p,sh))=>bool_decide(key=addr) &&read_path_check p|_=>false end.
Example read_helpers_checked:forallb YenT read_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YenU f:YenP f=true ->exists p sh,FLOOKUP Yi f=Some([(addr,One)],(p,sh)) /\read_path_check p=true.
Proof.
intros Name;unfold YenP in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof read_helpers_checked as All;rewrite forallb_forall in All;specialize(All f In).
unfold YenT in All.
destruct(FLOOKUP Yi f)as[[params[p sh]]|];try discriminate All.
destruct params as[|[key shape]rest];try discriminate All;destruct rest;destruct shape;try discriminate All.
apply andb_true_iff in All as[Eq Check];apply bool_decide_spec in Eq;subst key;eauto.
Qed.
Lemma YenV {F}(x:state 64 F)f body ls rt w key:code x=Yi ->Ya x key w ->YenP f=true ->QJ.entry_call x f[Var Local key]body ls rt ->read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name(vs&A&L&Tick).
destruct(YenU f Name)as(p&sh&Fn&Check).
cbn[extra.OPT_MMAP eval]in A;rewrite Word in A;injection A as<-.
rewrite C in L;destruct(Yd8 f addr _ body ls rt p sh Fn L)as(v&E&Local& ->).
injection E as<-;exact(conj Check Local).
Qed.
Lemma YenW {F}(x:state 64 F)f args body ls rt w:code x=Yi ->Ya x addr w ->YenP f=true ->YenR args=true ->QJ.entry_call x f args body ls rt ->read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name Arg;destruct args as[|e rest];[discriminate Arg|].
destruct e;try discriminate Arg.
cbn[YenR]in Arg;match type of Arg with context[match ?where_ with _=>_ end]=>destruct where_;try discriminate Arg end.
destruct rest;try discriminate Arg.
apply bool_decide_spec in Arg;subst;exact(YenV x f body ls rt w addr C Word Name).
Qed.
Lemma YenX {F}(x:state 64 F)f args body ls rt w:code x=Yi ->Ya x addr w ->YenS f args=true ->QJ.entry_call x f args body ls rt ->excludes_site read_mark YenQ body=true \/(read_path_check body=true/\Ya(set_locals ls(dec_clock x))addr w).
Proof.
intros C Name E En;apply orb_true_iff in E as[Out|Known].
- left;exact(YeL _ _ read_helpers_closed _ _ _ _ _ _ C En Out).
- apply andb_true_iff in Known as[H A];right;exact(YenW x f args body ls rt w C Name H A En).
Qed.
Theorem YenY {F} root(start:state 64 F)w:code start=Yi ->read_path_check root=true ->Ya start addr w ->forall target s,reached root start target s ->read_mark target=true ->Ya s addr w.
Proof.
intros Code Checked Named target s Reach Observe.
assert(Path:excludes_site read_mark YenQ target=true \/ (read_path_check target=true/\Ya s addr w)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YBS _ _ read_helpers_closed _ _ _ _ C Step Closed)|].
destruct Step;cbn[read_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. unfold Ya in*;rewrite(Ybf _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- destruct kind as[[dst[handler|]]|];[discriminate Check| |];eapply YenX;eauto.
- eapply YenX;[exact C|exact Bound| |eassumption];tauto.
- right;split;[tauto|exact Bound].
- right;split;[cbn[read_path_check];apply andb_true_iff;tauto|].
unfold Ya in*;rewrite(Ybf _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with|-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaS _ _ read_helpers_closed target s target s(YJ _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.
Example deploy_read_path:read_path_check(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb3i.
Module Qb3j.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qak Qxi Qb3i QJ Qaf QCc Qhl Qa9t Qav QN QT QbS QdZ QacR Qhk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YenZ(q:prog 64):=match q with|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "daddr") &&bool_decide(name=strlit "ext_code_of") |_=>false end.
Example delegated_key_call_check:forallb(YaG YenZ Yo7)(functions guestAst)=true/\ scoped_slot(strlit "daddr")YenZ Yo7 Yla=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yena {F}(copied u:state 64 F)q key:code copied=Yi ->Ya copied(strlit "daddr")key ->reached Yla copied q u ->YenZ q=true ->Ya u(strlit "daddr")key.
Proof.
intros C Word At Mark;unfold Ya.
rewrite(YbQi(strlit "daddr")YenZ Yo7(proj1 delegated_key_call_check)Yla(proj2 delegated_key_call_check)copied u q C At Mark);exact Word.
Qed.
Theorem Yenb {F}(copied u a:state 64 F)q body ls rt tab key top owns:code copied=Yi ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n top ->reached Yla copied q u ->YenZ q=true ->QJ.entry_call u(strlit "ext_code_of")[Var Local(strlit "daddr")]body ls rt ->reached body(set_locals ls(dec_clock u))(Ylh tab)a -> (tab=Yti \/tab=block_reads) ->Ya a(strlit "addr")key/\Yca 20(Yai owns key top)key.
Proof.
intros C D Al Fit At Mark En It Cases.
pose proof(Yena copied u q key C D At Mark)as Word.
pose proof(YJ _ _ C _ _ At)as Cu.
destruct(YenV u(strlit "ext_code_of")body ls rt key(strlit "daddr")Cu Word eq_refl En)as(Check&Bind).
split.
- apply(YenY body(set_locals ls(dec_clock u))key Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
- split;[pose proof(w2n_lt top);lia|exact(YsO key top owns Al Fit)].
Qed.
End Qb3j.
Module QPk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab Qgk Qbf Qdu QWs Qao QJ QG QN QT Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import QjA QfD Qhk QEj Qvy QcK Qb0l Qlf QbW Qa2 Qxi.
Definition Yenc p:=Yl5 p|| (YX0 p||Y5b p).
Definition Yend f:=YbRJ f||bool_decide(f=strlit "alloc") ||arithmetic_reader 8 f.
Definition outside_copy f:=Yend f&&negb(bool_decide(f=strlit "memcpy")).
Definition copy_leaf(p:prog 64):=YWH p&&bool_decide(p=YzX).
Definition dispatch_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false].
Definition Yene p:=forallb(fun key=>call_global_check key(preserves_key key 4)p)(strlit "heap_ptr"::dispatch_names).
Example fee_names_checked:Yene(Yh guestFn_charge_gas)=true/\Yene(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yenf {F}(x z:state 64 F)f args body ls rt r:code x=Yi ->YpT f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->forall key,List.In key(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)key=FLOOKUP(globals x)key.
Proof.
intros C Fee(vs&Args&Lookup&Tick)Run key I.
assert(Check:Yene body=true).
{ unfold YpT in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- pose proof(Yak x _ _ _ _ _ _ _ _ C(eq_refl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))Lookup)as ->;exact(proj1 fee_names_checked).
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;exact(proj2 fee_names_checked). }
unfold Yene in Check;rewrite forallb_forall in Check.
exact(YbP key _(YbL key 4)body(Check key I)(set_locals ls(dec_clock x))z r C Run).
Qed.
Import Qb3g Qb3h Qb3j.
Definition Yeng(q:prog 64):=match q with|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account") |_=>false end.
Definition Yenh(q:prog 64):=match q with|Call _ name[Var Local k]=>bool_decide(name=strlit "warm_address") &&bool_decide(k=strlit "daddr") |_=>false end.
Definition Y26 q f:=negb(Yyu f) ||bool_decide(f=strlit "compute_jumpdests") ||YZ8 q||Yeng q.
Definition YN9 q f:=negb(Yyu f) ||YenZ q||Yenh q.
Example dispatch_phase_plans:site_invariant_check(fun q=>copy_leaf q||Yenc q)(fun q f=>outside_copy f&&Y26 q f)YaL=true/\ site_invariant_check(fun q=>false||Yenc q)(fun q f=>outside_copy f&&YN9 q f)Yla=true.
Proof.
vm_compute;split;try reflexivity.
match goal with|-context[?d(?left= ?right)]=>destruct(d(left=right));[reflexivity|congruence]end.
Qed.
Import Qbb QjQ.
End QPk.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau QbM Qa0 QeJ Qar Qfq Qae QaT Qa7 QQ QT QJ QZ QaP QbW Qks Qeh Qbi QaQ Qiq Qdr Qbk QbA Qde Qeo Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QQ Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qbi Qbk QbA Qde Qa0 Qa7 QaQ QpU QkZ QBq Qwj QVq Qoq QcF Qj2.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:= (YZ s bs tx msg fence first owns/\ YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h parts records zones=>if warm then YcI parts records zones packet bytes/\YBO s h parts records zones msg else YcI parts records zones packet bytes)).
Theorem Yeni(warm:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->mapped s ->registered_by_mode warm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->registered_by_mode warm t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros OldPrefix M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Extra&IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Away).
destruct(YcF s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcV t top dir parts records zones).
{ eapply(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(Yvq s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(YnP s hp dir parts records zones Dir b k Piece)as(_&_&End);apply Keep;lia. }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Ydn s hp index b k Ready S).
destruct Ready as(Base&W&Wide&Live);pose proof(YhH s hp _ _ _ _ Live Base Wide b k S)as(_&_&End);apply Keep;lia. }
assert(ExtraT:(if warm then YcI parts records zones packet bytes/\YBO t top parts records zones msg else YcI parts records zones packet bytes)).
{ destruct warm;[destruct Extra as(Packet&Heat);split;[exact Packet|]|exact Extra].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeYe s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Yls;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
Qed.
Theorem Yenj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->mapped s ->YbB s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof. apply(Yeni false). Qed.
End Qb3k.
Module Qb3l.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qbh Qau Qfq Qa7 Qar.
Import alignment.
Import QbA.
Import alignment.
Import QbW QaC QaL Qat QbA Qzv Qab QgI.
Local Abbreviation allocation:=(YhT false).
Import Qb3X Qoq.
Theorem Yenk {F}(s t:state 64 F)msg hp(top:word 64)index warm:YbG s msg ->Yn s hp ->w2n msg+176<=w2n hp ->w2n hp<=w2n top ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq index)) ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->YaC s hp index ->List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybj s hp r) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YA msg 176 a ->memory t a=memory s a) -> (forall b k a,YV index b k ->YA b k a ->memory t a=memory s a) -> (forall r,List.In r warm ->forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YbG t msg.
Proof.
intros S Ptr Limit Grow Name Nt Ready Bound Live Dom Byte Msg Ix W.
refine(Yemf s t msg hp top index index warm S Ptr Limit Name Ready(eq_trans Nt Name)_ eq_refl(or_introl eq_refl)Bound _ Live _).
- destruct Ready as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes index)_ Old Grow Fit eq_refl Dom Byte Ix).
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Msg)|exact Bound].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Live r I)as(L&Fit&Wide&Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(Yl6 s t hp top _ _ _(table_lanes r)_ Old Grow Fit eq_refl Dom Byte(W r I)).
Qed.
End Qb3l.
Module Qb3m.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qay Qau Qfq QbM Qa7.
Import alignment.
Import alignment.
Import Qfi QaC Qat QbS Qzv Qab QgI.
Local Abbreviation allocation:=(YhT false).
Import Qb3l Qa9 QhH.
Theorem Yenl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YD bs in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbG s msg ->Yal bs tx ->w2n key+52<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n key \/w2n key+52<=w2n a ->memory t a=memory s a) ->YbG t msg.
Proof.
intros owns key((h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More) &hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable(Before&After)Early Names Dom Byte W.
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
refine(Yenk s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name ltac:(now rewrite Names)Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L E];apply W;right;lia.
- intros b k a Seg[L E];pose proof(Ydn s hp index b k Ready Seg);apply W;right;lia.
- intros r I b k a Seg[L E];apply W;destruct(proj2(proj1 Gr r(in_or_app _ _ _(or_intror I)))key 64 b k Own Seg);[right|left];lia.
Qed.
End Qb3m.
Module Qb3n.
Import Qat Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QgU QbX Qab Qau Qfq QbM Qa7 Qar.
Import alignment.
Import QbC.
Import alignment.
Import QbW Qfi QaC Qat QbS Qbi Qzv Qaa Qab QgI.
Local Abbreviation allocation:=(YhT false).
Import Qb3l.
Theorem Yenm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbG s msg ->Yn s hp ->w2n hp<=w2n top ->lo<=w2n bs ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,lo<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory t a=memory s a) ->YbG t msg.
Proof.
intros owns(Rt&h&parts&records&zones&old&fresh&index&Ph&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)S H Grow Low IxLo Before Hi Nt Dom Byte Keep.
destruct Rt as(h0&os&fs&ws&P0&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&More).
unfold Yn in H,Ph,P0;rewrite H in Ph,P0;injection Ph as<-;injection P0 as<-.
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;auto. }
refine(Yenk s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L U];apply Keep;try lia;right;lia.
- intros b k a Seg[L U];pose proof(Ydn s hp index b k Ready Seg).
apply Keep;try lia;destruct(Scratch buf 64 b k(conj eq_refl eq_refl)Seg);[right|left];lia.
- intros r I b k a Seg[L U];destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as((Base&W&Wide&Live) &Avoid).
destruct(YcF s hp _ _ _ _ Live Base Wide b k Seg)as(Lb&Min&End).
pose proof(Avoid _ _ _ _ Prefix Seg)as Pos;unfold YU in Pos;change(w2n(n2w 88:word 64))with 88 in Pos.
apply Keep;try lia;destruct(Avoid _ _ _ _ Buf Seg);[right|left];lia.
Qed.
End Qb3n.
Module Qb3o.
Import Qat Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QgU Qan Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qg5 Qhu QcR QcQ.
Import alignment.
Import QE0 Qfi QaC Qat QbS QgI Qb3n.
Theorem Yenn input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbG en msg ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YbG last msg.
Proof.
intros owns D start At Nib lo L F I U P Inv Before HiBuf Stable Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yenm en last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp lo Inv Stable Hp(N.le_refl _)L I Before HiBuf _ Dom Byte _).
- exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- intros a Low End _;exact(Old a Low End).
Qed.
End Qb3o.
Module Qb3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ QY QbN QaV QcB Qav QC4 QBp Qax Qae Qad QU Qc4 QbG QFN Qdl QeZ.
Import panSem.
Import Qad Qax QN QU QQ QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaY Qa6 Qf1 QaN Qas Qva Qan QG Qah Qaw.
Import Qke.
Import QN QJ Qco Qaf ProtectedGlobal.
Import Qag Qaq Qav QY Qae Qad.
Import alignment.
Import Qan Qhk QbN QaV Qax Qx4 QhK QC4 QCG QeT Qf7 QaP QaY QlN.
Import list.
Import extra.
Import QaEl QFN QT QN QJ Qaf Qaq QhK Qav QcB Qw6 QcR QG QY QQ QU Qbb QaP Qad QFY QBp Qai QbG Qyp Qgq Qx4 QF4 QbD QWs QaI Qah Qhk Qas Qae Qaw.
Import SourceSemantics.
Import Qas QY QlN.
Import Qdl QeZ Qcj Qgq QN QT QJ QG QQ QaT Qae Qad Qab QU Qh8 Qhl Qax QaX Qgk QcY Qbf QWs Qco Qdu QbD Qaq Qaf Qk5 QaCl QhK QbJ QaEj Qc4 QaI QcR Qw6 Qai.
Import Qag.
Import Base.
Import Qm0 QRa Qb0 Qcx QnX QcR Qcr Qai Qag Qav QQ QG QJ Qaf QN QT QY Qah Qaw Qae Qas Qad Qan QaX3 QFo QC4.
Import panLang.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yeno {F} mark parent(wrapper u:state 64 F)q:YqB mark parent ->excludes_site(Yij mark(Yjr mark))(fun _=>true)root_read=true ->mark root_read=false ->collect_sites(Yjr mark)root_read=[] ->code wrapper=Yi ->reached root_read wrapper q u ->mark q=true ->exists x,reached root_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygd mark _ _ D P root_read wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C Visit Here)as I.
unfold YeI in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN3(Yjr mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma Yenp {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycuh name n seq in YqB mark seq ->YqB seqmark bind ->excludes_site(Yij mark(Yjr mark))(fun _=>true)root_read=true ->excludes_site(Yij seqmark(Yjr seqmark))(fun _=>true)root_read=true ->mark root_read=false ->seqmark root_read=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaG allocmark Qc4.writer_family)(functions guestAst)=true) ->collect_sites(Yjr mark)root_read=[] ->collect_sites(Yjr seqmark)root_read=[] ->YDZ root_read=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper call caller ->exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(Yeno mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Yeno seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(YpF allocmark root_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YJ _ _ C _ _ Alloc)as Ce.
unfold bind,Ycuh in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yex in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Theorem Yenq {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper YLh caller ->exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
apply(Yenp wrapper caller base YLh hash_tail(strlit "h")32 hash_site YbpJ YbpK);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem Yenr {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper YwC caller ->exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yy.
Proof.
apply(Yenp wrapper caller base YwC decode_tail(strlit "a")56 YIj YcNo YcNp);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example only_witness_hash_sr:forallb(YaG YbpL Yo7)(functions guestAst)=true/\excludes_site YbpL Yo7 root_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma Yens {F}(en s:state 64 F)p args:code en=Yi ->reached root_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaS _ _(proj1 only_witness_hash_sr)_ _ _ _ C(proj2 only_witness_hash_sr)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpL ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem Yent {F}(start en:state 64 F)base addr p args initial:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->Yn en base ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->w2n YG<=w2n addr ->YN p(strlit "keccak256")args ->YcQ root_read en(Ynj addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=Yi6 addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YJ _ _(proj1 M)_ _ All)as C.
pose proof(Yens en s p args(YJ _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Ybox _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YnQ 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Yenq en s base(YJ _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbpP start s YLh M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpH=Some vs)in A;cbn[YbpH extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybmo entry t Yc2 Yc1 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YyR,Yiy,Yn5;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yenu {F}(start wrapper s:state 64 F)base p args b ls rt:code start=Yi ->reached QG.entry_call start root_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper p s ->YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yy.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YIj p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybox _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(Yenr wrapper s base(YJ _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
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
Theorem Yenv {F}(start wrapper s:state 64 F)base lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start root_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper YwC s ->lower<=clock s ->exists hp fp sp,YaH s hp fp sp/\ YbA hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y7 s).
{ refine(Yld YIj start s YwC lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YpF YIj root_read wrapper s YwC(w2n base)decoder_call_allocations(YJ _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem Yenw input ctxt s0 k(en last:state 64 _)base a lower result site args initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YN site(strlit "decode_account_from_leaf")args ->YcQ root_read en(Ynj a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(Yenu start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YIj site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybox _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Yw5 _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Yenv start en u base lower M(Yab _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(Ycuu start u t YwC args b ls rt r a out M(Yab _ _ _ D)All Here Enter(YZA input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Ynj in*;rewrite Cell;exact Prior.
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yenx f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition Yeny f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check_sr:Ye9 Yl5(call_frame_check Yenx Yeny 16 16)root_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yenz:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition Yeo0 f:=existsb(fun g=>bool_decide(f=g))Yenz.
Definition Yeo1 {F}(s:state 64 F)(a:word 64):= (forall p f args,Yenx f=true ->YN p f args ->YcQ root_read s(Ynj a(memory s a))p f args) /\ (forall p st f args b ls rt,reached root_read s p st ->YN p f args ->Yeny f=true ->QJ.entry_call st f args b ls rt ->Yfs b(set_locals ls(dec_clock st))a).
Lemma YEA {F}(s t:state 64 F)a rv:code s=Yi ->Yeo1 s a ->evaluate(root_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:Yea root_read s(Ynj a(memory s a))root_read).
{ apply(Yzj root_read s(Ynj a(memory s a)) (YxQ a(memory s a))Yl5(call_frame_check Yenx Yeny 16 16));[| |exact witness_row_check_sr].
- intros q Pure u o z Site In E _;apply(YxQ a(memory s a)u z);[|exact In].
exact(YdA _(@YhD F)q Pure u z o(YJ _ _ C _ _ Site)E).
- intros p f args Good Here;exact(YbpR Yenx Yeny 16 root_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Opaque Yi.
Open Scope N_scope.
Lemma Yeo2 {F}(en s:state 64 F)p args:code en=Yi ->reached root_read en p s ->YN p(strlit "key_to_nibbles")args ->args=YboS.
Proof.
intros C At Here;pose proof(YaS YboT Yo7(proj1 dispatch_key_arguments)root_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboT]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YQu)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma Yeo3 {F}(en s:state 64 F)site args b ls rt buf addr:code en=Yi ->reached root_read en site s ->YN site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaF=Some(ValWord buf) ->w2n buf+64<=w2n addr ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(Yeo2 en s site args C At Here)as ->.
change(FLOOKUP(globals s)YQu=Some(ValWord buf))in Buf.
cbn[YboS extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YboR _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key_sr:forallb(Qag.entry_ok YaF Yeo0)(functions guestAst)=true/\keeps_key YaF Yeo0 root_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YEQ input ctxt s0 k en last base nib a lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Yeo1 en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold Yenx in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(Yent start en base a p args(memory en a)M(Yab _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(Yenw input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaj YaF Yeo0(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as K.
apply(Yeo3 en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
  Local Transparent evaluate Yi guestAst.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example witness_decode_keeps_cache_pointer_sr:keeps_key(strlit "ws")Ynm root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeo4 input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys root_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en base ->w2n hp<=w2n base<=w2n Yy ->Ya5 start ws ->YbY en hp ws item ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yn last stop/\ w2n base<=w2n stop<=w2n Yy/\ YbY last stop ws item/\ (forall lo hi,YGF en ws hp lo hi ->YGF last ws hp lo hi) /\ YXz start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YJ _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(Yj3 input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(YhV root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (root_read,en)Ce witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YXz start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YEA en last addr ret Ce);[|exact Run].
exact(YEQ input ctxt s0 k en last base nib addr lower ret D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YzS en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Ycnm en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qb3p.
Module Qb3q.
Import Qat Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac QgU Qan Qcr Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbC QgF Qaq Qci Qd6 Qcr Qg5 Qhu QcR QcQ.
Import alignment.
Import QbW Qb3k Qfi QaC Qat QbS Qb3p.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yrs)(functions guestAst) &&keeps_key key Yrs after_block_read&&keeps_key key Yrs(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YEA en last x rv C);[|exact Run].
apply(YEQ input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(YhV body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgD en).
{ exists hp;split;[exact Hp|unfold Yuj;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeni warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yrs body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
Qed.
Theorem Y6L input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)nib rv(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof. apply(account_witness_mode true after_block_read);now left. Qed.
Theorem Yeo5 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intro owns;apply(Y6L input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv owns).
left;left;left;unfold Ybz;right;right;right;right;right;auto.
Qed.
End Qb3q.
Module QUN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QY QaV QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaV Qut Qbg.
Local Opaque functions keeps_key Qag.entry_ok YE6 forallb.
Import QcR Qj3 QiT QG9 Qb7.
Local Transparent Yi.
Import Qm0 QdV.
Theorem Yks input ctxt s0 k init en p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas init ->reached Yas init p en ->FLOOKUP(globals en)YaF=FLOOKUP(globals(YcG start))YaF.
Proof.
intros D start Init At.
assert(C:code start=Yi)by(change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)).
destruct output_workspace_checks as(_&_&_&Closed&Root&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad Init)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yd7 _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Reach)Stable(reached_trans _ _ _ _ _ _ Sub At))).
exact(Y5q input ctxt s0 k st D Reach).
Qed.
End QUN.
Module Qb3r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QJ Qaf QY Qp8 Qgs Qbg QaV Qbt QaI Qfp QjA QcK QjQ Qfi QgI QaC QbS Qat Qaa QbC Qg2 QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3o Qb3q QcQ Qai Qg5 Qhu QcR Qan QUN Qxv Qd2 QaxA QfH QEv Qbm.
Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ybc start pl ->exists nib,FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(YFp input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Yks input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma Y4F {F}(en z:state 64 F)r:code en=Yi ->evaluate(after_block_read,en)=(r,z) ->YaZ r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag v|]|];try contradiction.
- now exists v.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjZ(after_block_read,en)C ltac:(vm_compute;reflexivity)_ _ E v eq_refl).
- change(evaluate(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),en)=(None,z))in E.
destruct(YBo _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&b&ls&rt&val&mid&last&_&_&_&_&_&_&Tail&_).
exfalso;exact(YeHc _ _ _ Tail).
Qed.
Theorem Yeo6 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg in(forall b len,Yai base packet stop b len ->owns b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(r,z) ->YaZ r ->lower<=clock z ->scan en ->scan z/\forall a,YiZ pl bo a ->memory z a=memory en a.
Proof.
intros base scan Sub D start At Nib NB SB Pbs Bbo Bar Floor Before Buf Pl Bo U P Run Flow Cut(Gr&Ix).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
destruct(Y4F en z r C Run Flow)as[v ->].
split;[split|].
- refine(Y6L input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns _ D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P Gr Run Cut).
apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto.
- refine(Yenn input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P _ Before Buf Ix Run Cut).
exact(conj(YdZ en bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- destruct(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&End&Top&_).
intros a A;assert(Bounds:w2n pl<=w2n a/\w2n a+8<=w2n h).
{ destruct A as[L|[Lo Hi]];[|lia];destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
apply(YkD en z a v C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en z h nib a lower v D At Ptr Max ltac:(lia)Nib);try assumption;lia.
Qed.
Theorem Yeo7 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai(fun b len=>base b len \/(b=bo/\len=Ydk bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(r,z) ->YaZ r ->lower<=clock z ->scan en ->scan z/\forall a,YiZ pl bo a ->memory z a=memory en a.
Proof.
intros base owns scan.
apply(Yeo6 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r owns).
intros b len[I|I];[left;now left|now right].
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
Import QbD Qdu Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QSO Qgk Qbf QcY QN QT QaW Qbm QaU QcK.
Local Opaque evaluate Yi guestAst.
Fixpoint phrase_tree_check(phrase:prog 64->bool)(leaf:funname->bool)(fuel:nat)f:bool:=if leaf f then true else if arithmetic_reader 8 f then true else match fuel with|O=>false|S n=>match FLOOKUP Yi f with|Some(_,(body,_))=>Ye9(fun q=>phrase q||Yl5 q) (phrase_tree_check phrase leaf n)body|None=>false end end.
Theorem Yeo8 {F} root(start:state 64 F)(P:state 64 F->Prop)lower phrase leaf:mapped start -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall q u r z,phrase q=true ->reached root start q u ->evaluate(q,u)=(r,z) ->YaZ r ->lower<=clock z ->P u ->P z) -> (forall q f xs u b ls rt r z,leaf f=true ->reached root start q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z) ->forall fuel q f xs u b ls rt r z,phrase_tree_check phrase leaf fuel f=true ->reached root start q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z.
Proof.
intros M Same Atom Terminal;induction fuel as[|n IH];intros q f xs u b ls rt r z Pass At Here Enter call Eval Flow Cut Live;cbn[phrase_tree_check]in Pass;destruct(leaf f)eqn:Base in Pass;try solve[exact(Terminal _ _ _ _ _ _ _ _ _ Base At Here Enter Eval Flow Cut Live)].
all:pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
all:destruct(arithmetic_reader 8 f)eqn:Read in Pass;try solve[destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(Yb2 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live)].
- discriminate Pass.
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YbI root start q u f xs p ls rt At Here Enter)as Root;fold call in Root.
assert(Plan:Yea p call P p).
{ refine(Y1B p call P _(phrase_tree_check phrase leaf n)p Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test(reached_trans _ _ _ _ _ _ Root V)Run Out ltac:(lia)Old). }
pose proof(path_mapped p call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(YdA no_reads YhD a Good s t o(proj1 Ms)Run)D B Old).
- intros a name args Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbI p call a s name args body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(IH _ _ _ _ _ _ _ _ _ Good(reached_trans _ _ _ _ _ _ Root V)H En Run Out ltac:(lia) (Same s entry(path_mapped p call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
Definition Yeo9:=phrase_tree_check(fun _=>false).
Definition YeoA {F} root(start:state 64 F)P lower leaf M Same:=Yeo8 root start P lower(fun _=>false)leaf M Same(fun q u r z Bad=>ltac:(discriminate)).
End Qb3s.
Module Qb3t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaK Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc QaYY QTy Qck Qay QDg QaL Qha Qau QbA Qa7 QcI Q8w QtX QkU Qcv Qfj QgN Qbk QTf Qbh Qeq Q7n QhH Qbb.
Lemma YeoB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaR s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->YdS s t(w2n(YD bs))52 ->Yao t base(record_offset spec)(Yq item) /\YaR t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Lo Roof Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof(Y6n s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaU s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybo s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|]];unfold base;destruct blk;rewrite Yo by(pose proof(w2n_lt hp);lia);[left|right];lia.
- apply(Yrr t hp stop q Grow);apply(YeM s t hp q R Dom Byte).
intros b len a Seg[L Top];pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Sep.
unfold YU in Sep;apply Keep;lia.
Qed.
Theorem YeoC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Yf5 s tx(YD bs) ->Yb1 s bs tx ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->YdS s t(w2n(YD bs))52 ->Yf5 t tx(YD bs) /\Yb1 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Lo Roof Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YeoB s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Lo Roof Keep)as(Cs&Cr).
destruct(YeoB s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Lo Roof Keep)as(As&Ar).
destruct(YeoB s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Lo Roof Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3t.
Module Qb3u.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qck QDg QbC QaL Qha Qau QbA Qa7 QcI Q8w QtX Qcv QgN Qbk QTf Qbh QcJ.
Lemma YeoD {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp q r spec:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec tx_rows ->Yao s tx(record_offset spec)(Yq q) ->YaR s hp q ->Yao s bs 72(Yq r) ->YaR s hp r ->Yau(YV q)r/\w2n bs+80<=w2n(Yq r).
Proof.
intros(h&old&fresh&H&Al&Lim&BsLo&TxLo&BG&TG&Block&Tx&ND&Group&Bounds)Ptr In Sq Rq Sr Rr.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Mem)as(pre&ab&post&Eo&Sb&_).
destruct(Ybo s tx _ fresh spec Tx In)as(pr&aq&ps&Ef&Sa&_).
assert(Ib:List.In ab(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Iq:List.In aq fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In aq(old++fresh))by(apply in_or_app;auto).
pose proof(Y6n s hp _ _ Group)as Gr.
destruct(proj1 Gr ab Ib)as(Rb&Away).
assert(Eb:r=ab)by(apply(Ya8 s hp hp r ab(proj1 Rr)Rb);pose proof(proj2 Sr);pose proof(proj2 Sb);change(record_offset YaJ)with 72 in*;congruence).
assert(Ea:q=aq)by(apply(Ya8 s hp hp q aq(proj1 Rq)(proj1(proj1 Gr aq Ia)));pose proof(proj2 Sq);pose proof(proj2 Sa);congruence).
subst r q;split.
- apply(proj2 Gr ab aq Ib Ia);intro Same.
assert(Cut:old++fresh=pre++ab::(post++fresh))by(rewrite Eo,<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq ab)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(O:YdC(Ybz bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[L|L];change(w2n(n2w 88:word 64))with 88 in*;destruct Rb as(Base&_);unfold sourceBase in Base;lia.
Qed.
End Qb3u.
Module Qb3v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 QcI QkU QtC QadB QqV.
Theorem YeoE {F}(s t:state 64 F)owner hp item off name key:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yao s owner off(Yq item) ->YaR s hp item ->w2n key+Yav item+7<=w2n(Yq item) ->Ya s(strlit name)key ->evaluate(Yd5 off name,s)=(None,t) ->exists stop out,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq out=Yq item/\Yav out=Yav item/\YaR t stop out.
Proof.
intros M H Al Lim Ts Slot Row Older Key Run.
destruct(YlX s t _ name owner(Yq item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
pose proof(YiF s en hp item Entry Row)as Re.
destruct(YpM en fin hp rv Me He Al Lim Body)as(_&stop&P&A&Span).
assert(Pt:Yn t stop)by(change(Yn(Yl t)stop);rewrite Exit;exact P).
destruct(YdB1 en fin hp item key _ rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Hp&_&Grown)].
- exists stop,item;split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(Yrr t hp stop item(proj1 Span)(YiF fin t hp item Exit Same)).
- unfold Yn in Hp;rewrite P in Hp;injection Hp as<-.
exists stop,(relocated_row item hp ns ord);split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(YiF fin t stop _ Exit Grown).
Qed.
End Qb3v.
Module Qb3w.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qqa.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qck Qay QDg QbC Qha Qau Qbi Qa7 QcI Q8w QtX QkU QqV Qfj QgN QTf QrW Qbh QcJ Qb3u Qvu Qeq QadB QtC Q7n.
Theorem YeoF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->Yf5 s tx(YD bs) ->Yb1 s bs tx ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya2 t bs pl rows n bo arr tx log builder/\Yf5 t tx(YD bs) /\Yb1 t bs tx.
Proof.
intros M G(hc&c&Hc&Sc&Rc&Wc&Floor) ((ha&a&Ha&Sa&Ra&Wa) &hp&r&H&Sr&R&Width)Low High Addr Run.
pose proof G as(h&old&fresh&Pg&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yn in Pg,Hc,Ha;rewrite H in Pg,Hc,Ha;injection Pg as<-;injection Hc as<-;injection Ha as<-.
destruct(YeoD s bs pl rows n bo arr tx log builder hp a r(Build_record_table 8 20 24 32)G H(or_introl eq_refl)Sa Ra Sr R)as(AwayA&Base).
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(YeoD s bs pl rows n bo arr tx log builder hp c r _ G H Cin Sc Rc Sr R)as(AwayC&_).
destruct(Yd3M s t bs pl rows n bo arr tx log builder addr ret M G Low High Addr Run)as(Gt&Outer).
destruct(YpK s t bs(Yq r)ret(proj1 M)BG Sr Run)as(en&fin&rv&key&Entry&Exit&Key&T&K&V&Body).
unfold Ya in Key,Addr;rewrite Addr in Key;injection Key as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
pose proof(YiF s en hp r Entry R)as Re.
destruct(YpM en fin hp rv Me He Al Lim Body)as(_&stop&Pf&As&Span).
assert(Pt:Yn t stop)by(change(Yn(Yl t)stop);rewrite Exit;exact Pf).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yk7 en fin hp r addr(n2w 1)rv(proj1 Re)He Lim Me T K V Body)as Keep.
assert(Peer:forall q,YaR s hp q ->Yau(YV q)r ->YaR t stop q).
{ intros q Rq Away;apply(Yrr t hp stop q(proj1 Span));apply(YeM s t hp q Rq Dom Byte).
intros b len cell Seg Word;pose proof Rq as((BaseQ&W&Str&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep BaseQ Str b len Seg)as(L&Nn&End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep b len cell L Nn End(proj1(YfH _ _)Away b len Seg)Word). }
assert(TxSlot:forall off tab,off+8<=72 ->Yao s tx off tab ->Yao t tx off tab).
{ intros off tab Off(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite(Outer tx 72 _(or_intror(conj eq_refl eq_refl)));[exact Cell|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
split;[exact Gt|split].
- exists stop,c;split;[exact Pt|split;[exact(TxSlot 40 _ ltac:(lia)Sc)|exact(conj(Peer c Rc AwayC)(conj Wc Floor))]].
- split;[exists stop,a;exact(conj Pt(conj(TxSlot 8 _ ltac:(lia)Sa)(conj(Peer a Ra AwayA)Wa)))|].
assert(Bslot:Yao t bs 72(Yq r)).
{ destruct Sr as(D&Cell);split;[now rewrite Dom|].
assert(O:YdC(Ybz bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;auto).
unfold Yj in*;rewrite(Outer _ _ _ O);[exact Cell|unfold YA;change(w2n(n2w 88:word 64))with 88;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Older:w2n addr+Yav r+7<=w2n(Yq r))by(rewrite Width;lia).
destruct(YdB1 en fin hp r addr(Word(n2w 1))rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns&ord&endp&Pe&_&Grow)].
+exists stop,r;exact(conj Pt(conj Bslot(conj(Yrr t hp stop r(proj1 Span)(YiF fin t hp r Exit Same))Width))).
+unfold Yn in Pe;rewrite Pf in Pe;injection Pe as<-;exists stop,(relocated_row r hp ns ord);exact(conj Pt(conj Bslot(conj(YiF fin t stop _ Exit Grow)Width))).
Qed.
End Qb3w.
Module Qb3x.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaK Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qck Qay QDg QbC QaL Qha Qau QbA Qbi Qa7 QcI Q8w QtX QkU Qcv Qfj QgN Qbk QTf Qbh QcJ Qeq Q7n.
Lemma YeoG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaR s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yao t base(record_offset spec)(Yq item) /\YaR t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof(Y6n s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaU s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybo s base _ _ spec Rep Member)as(pre&q&post&Eq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrr t hp stop q Grow);apply(YeM s t hp q R Dom Byte).
assert(O:YdC(Ybz bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
intros b len a Seg[L Top];pose proof Ready as(Base&W&Str&Contents).
destruct(YcF s hp _ _ _ _ Contents Base Str b len Seg)as(First&Width&End).
destruct(Apart _ _ _ _ O Seg)as[Hi|Hi];change(w2n(n2w 88:word 64))with 88 in Hi;apply Keep;lia.
Qed.
Theorem YeoH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Yf5 s tx(YD bs) ->Yb1 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yf5 t tx(YD bs) /\Yb1 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YeoG s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(YeoG s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(YeoG s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qb3x.
Module Qb3y.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QgU Qan Qcr QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import Qck Qcr Qg5 Qhu QcQ QlB.
Import alignment.
Import Qb3x QtX Qeq.
Theorem YeoI input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 en bs pl rows n bo arr tx log builder ->Yf5 en tx(YD bs) ->Yb1 en bs tx ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yf5 last tx(YD bs) /\Yb1 last bs tx.
Proof.
intros D start Sys Site U P G Cache Indexes Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(Ycv6 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(YhV after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YeoH en last bs pl rows n bo arr tx log builder hp next G Hp H(proj1 Span)Cache Indexes Dom Byte Old).
Qed.
End Qb3y.
Module Qb3z.
Import QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import Qck QcQ.
Import alignment.
Import QJB QjH Qb3w Qb3y QtX Qeq QxN.
Definition YeoJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=Ya2 s bs pl rows n bo arr tx log builder/\Yf5 s tx(YD bs) /\Yb1 s bs tx.
Lemma YeoK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Yl t=Yl s ->YeoJ s bs pl rows n bo arr tx log builder ->YeoJ t bs pl rows n bo arr tx log builder.
Proof.
intros E(G&Cache&Ix);split;[change(Ya2(Yl t)bs pl rows n bo arr tx log builder);now rewrite E|exact(conj(YjB s t _ _ E Cache)(YdY s t _ _ E Ix))].
Qed.
Theorem YeoL input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YeoJ st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YeoJ last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exact(YeoK st last bs pl rows n bo arr tx log builder Eq G).
- destruct(YeoK st en bs pl rows n bo arr tx log builder Entry G)as(MarkG&Cache&Ix).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YeoF en fin bs pl rows n bo arr tx log builder target v Me MarkG Cache Ix Low High Key Mark)as Fin.
destruct(YeoK fin before bs pl rows n bo arr tx log builder Next Fin)as(Gw&Cw&Iw).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd5o input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
pose proof(YeoI input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Cw Iw Floor Read ltac:(lia))as Both.
exact(YeoK done_ last bs pl rows n bo arr tx log builder Exit(conj Gt Both)).
Qed.
End Qb3z.
Module Qb40.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qay QDg QbC QaL Qha Qau QbA Qbi Qa7 QcI Q8w QtX QkU Qcv Qfj QgN Qbk QTf QrW Qbh QcJ Qb3u Q7n Qb3v Qb3z Qaby.
Theorem YeoM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->YeoJ s bs pl rows n bo arr tx log builder ->Ya s(strlit "k")(YD bs) ->evaluate(Yd5 40 "k",s)=(None,t) ->YeoJ t bs pl rows n bo arr tx log builder.
Proof.
intros M(G& (hc&c&Hc&Sc&Rc&Wc&Floor) & (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Key Run.
pose proof G as(hp&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds).
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
set(buf:=YD bs)in*.
assert(Fit:w2n buf+64<=dimword 64).
{ pose proof(proj1 Rc)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((Off&Nn&Or) &_&_&_) &_).
change(w2n buf+64<=18446744073709551616);change(w2n hp<=2952790016)in Lim;lia. }
destruct(Yd5x s t bs pl rows n bo arr tx log builder M G Fit Key Run)as(Gt&Outer).
destruct(YeoE s t tx hp c 40 "k" buf M H Al Lim TG Sc Rc ltac:(rewrite Wc;lia)Key Run)as(stop&out&P&Al0&Grow&Same&Size&Ro).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
assert(Record:forall base len off tab,YdC(Ybz bs pl rows n log bo arr builder tx)tx base len ->off+8<=len ->Yao s base off tab ->Yao t base off tab).
{ intros base len off tab O Off(D&V);split;[now rewrite Dom|unfold Yj in*;rewrite(Outer base len _ O);[exact V|unfold YA;destruct(Bounds _ _ O)as(_&_&Top);rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
assert(TxO:YdC(Ybz bs pl rows n log bo arr builder tx)tx tx 72)by(right;auto).
assert(BO:YdC(Ybz bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
destruct(YlX s t 40 "k" tx(Yq c)buf(proj1 M)TG Sc Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
pose proof(Yk7 en fin hp c buf(n2w 1)rv(proj1(YiF s en hp c Entry Rc))He Lim Me T K V Body)as Keep.
pose proof(Y6n s hp _ _ Group)as Gr.
assert(Member:forall base specs items spec q,(forall x,List.In x items ->List.In x(old++fresh)) ->List.Forall2(YaU s base)specs items ->List.In spec specs ->Yao s base(record_offset spec)(Yq q) ->YaR s hp q ->List.In q(old++fresh)).
{ intros base specs items spec q Side Re In Slot R.
destruct(Ybo s base specs items spec Re In)as(pr&actual&po&E&S0&_).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite E;apply in_elt).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 R)(proj1(proj1 Gr actual I)));pose proof(proj2 Slot);pose proof(proj2 S0);congruence).
now rewrite Eq. }
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
assert(L:forall q,List.In q old ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
assert(Ri:forall q,List.In q fresh ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
pose proof(Member tx tx_rows fresh _ c Ri Tx Cin Sc Rc)as Ic.
assert(Peer:forall q,List.In q(old++fresh) ->YaR s hp q ->Yav q=20 ->YaR t stop q).
{ intros q Iq Rq Width;assert(Ne:Yq c<>Yq q)by(intro Eq;pose proof(Ya8 s hp hp c q(proj1 Rc)(proj1 Rq)Eq)as ->;lia).
apply(Yrr t hp stop q(proj1 Grow));apply(YeM s t hp q Rq Dom Endian);intros base len cell Seg Cont.
pose proof Rq as((B&W&Str&Rep) &_);destruct(YcF s hp _ _ _ _ Rep B Str base len Seg)as(Low&Bytes&End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep base len cell Low Bytes End(proj1(YfH _ _)(proj2 Gr c q Ic Iq Ne)base len Seg)Cont). }
split;[exact Gt|split].
- exists stop,out;split;[exact P|rewrite Same;split;[exact(Record tx 72 40 _ TxO ltac:(lia)Sc)|exact(conj Ro(conj(eq_trans Size Wc)Floor))]].
- split.
+exists stop,a;exact(conj P(conj(Record tx 72 8 _ TxO ltac:(lia)Sa)(conj(Peer a(Member tx tx_rows fresh(Build_record_table 8 20 24 32)a Ri Tx(or_introl eq_refl)Sa Ra)Ra Wa)Wa))).
+exists stop,b;exact(conj P(conj(Record bs 80 72 _ BO ltac:(lia)Sb)(conj(Peer b(Member bs _ old _ b L Block Bin Sb Rb)Rb Wb)Wb))).
Qed.
End Qb40.
Module Qb41.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Q9J QhN QhH Qck Qay.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya2 s bs pl rows n bo arr tx log builder ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ya2 t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yd2z s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qb3t Qb40 Qb3z Qeq QtX QxN.
Lemma YeoN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:YeoJ s bs pl rows n bo arr tx log builder ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeoJ t bs pl rows n bo arr tx log builder.
Proof.
intros(G&C&I)Data Dom Byte;pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
exact(conj(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)(conj(Yw0 s t _ _ C Gl Dom Byte Mem)(YFt s t _ _ I Gl Dom Byte Mem))).
Qed.
Theorem YeoO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YD bs in mapped s ->YeoJ s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YeoJ t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Ready Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(YeoN s t bs pl rows n bo arr tx log builder Ready Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YeoN s en bs pl rows n bo arr tx log builder Ready Before De Be)as Ren.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);destruct(YeoK en entry bs pl rows n bo arr tx log builder eq_refl Ren)as(Ge0&Ce&Ie);pose proof Ge0 as(hp&_&_&H&_);assert(Hz:Yn z hp)by(unfold Yn;rewrite Gz;exact H);pose proof(YeoC entry z bs pl rows n bo arr tx log builder hp hp Ge0 H Hz(N.le_refl _)Ce Ie(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Lo Floor Around)as Both;pose proof(Y6M entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YeoM u mid bs pl rows n bo arr tx log builder Mu(YeoK z u bs pl rows n bo arr tx log builder eq_refl(conj Gz0 Both))Key Write)as Gm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(YeoN mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qb41.
Module Qb42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qdg Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP Qxq QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qdg Qau Qa7 QcI Q8w QtX QTY QkU Qbh QTf QgN Qgg QHA Qxq QaoL.
Theorem YeoP {F}(s t:state 64 F)owner hp tab stop row name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->sourceBase<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp<=w2n Yy ->record_offset row+8<=72 ->YPK row ->YBE s owner tab stop row ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->globals t=globals s/\exists item,Yao t owner(record_offset row)(Yq item) /\ Yq item=tab/\Yav item=record_key_size row/\YaR t hp item.
Proof.
intros M Ts H Base Gap Lim Off Compat Stored Key Run.
destruct(ProofBatch0049.Qxq.YcaP s t owner hp tab stop row name key M Ts H ltac:(unfold sourceBase in Base;lia)Gap Lim Off Stored Key Run)as(G&SlotT&_).
destruct Stored as(Slot&Span&Empty).
destruct(YclM s tab stop row ltac:(lia)Compat Empty)as(item&Addr&Size&Str&Before).
destruct(YlX s t _ name owner tab key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(R:Ybj en stop item).
{ change(YaC(Yl s)stop item)in Before;rewrite<-Entry in Before;destruct Before as(B&W&Wide&C);split;[exact B|split;[exact W|split;[exact Wide|now apply YKF]]]. }
assert(Root:Yej en(Yq item)).
{ rewrite Addr;change(Yej(Yl en)tab);rewrite Entry;destruct Empty as(ks&ns&ord&half&_&_&Root&_);exact Root. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
rewrite<-Addr in T.
destruct(Yd4H en fin stop item _ rv R Root Me T V Body)as(_&Row).
split;[exact G|exists item;split;[now rewrite Addr|split;[exact Addr|split;[exact Size|]]]].
apply(Yrr t stop hp item(proj1 Lim));exact(YiF fin t stop item Exit Row).
Qed.
End Qb42.
Module Qb43.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QgK QaX QG Qae Qad.
Import SourceSemantics.
Import Qac QeE QaT QG Qd9.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU QbX Qgd Qay QtX Qeq QjB Qd9 Qab Qez QaT Qb42 QaYj QeE QcJ Qa0 QaoL.
Theorem YeoQ {F}(start sys mid mark after:state 64 F)target lower bs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->sourceBase<=w2n bs ->Ysy sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->exists tx,FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\Yf5 after tx(YD bs) /\Yb1 after bs tx.
Proof.
intros M B At U S Time Base Init(h&Ph&Floor)New E Key Mark.
destruct(Ytq start sys mid lower M B At U S Time New)as(tx&Ptr&Ts&Gbs&Dmid&_&Older).
change(Yn sys h)in Ph;unfold Yn in Ph;rewrite Ptr in Ph;injection Ph as<-.
pose proof(proj1(proj2 Init))as LowKey.
destruct(YPm start sys mid M B At New)as(owner&hp&_&Step&To&Hp&Al&Lim&Rows).
rewrite Ts in To;injection To as<-.
assert(MarkM:mapped mark)by(change(mapped(Yl mark));rewrite E;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M At))).
assert(Tm:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord tx));rewrite E;exact Ts).
assert(Hm:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite E;exact Hp).
change(records_in_order(Yl mid)tx(Yac tx(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&stop&Start&Stored&Bound&More).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(YeoP mark after tx hp src stop row "addr" target MarkM Tm Hm ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(8+8<=72);lia) (QcJ.tx_row_compatible row In)Stored Key Mark)as(Gl&item&Slot&Addr&Width&R).
assert(Ha:Yn after hp)by(unfold Yn;rewrite Gl;exact Hm).
assert(Ta:FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))by(now rewrite Gl).
destruct(YcvF start sys mid mark after target M B At New E Key Mark)as(o&top&src2&end2&_&_&Before&Span&_&T2&H2&_&_&Later).
rewrite Ta in T2;injection T2 as<-;unfold Yn in H2;rewrite Ha in H2;injection H2 as<-.
set(codeRow:=Build_record_table 40 52 56 8).
assert(Member:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow Member ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(One:records_in_order after tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Code|split|apply N.le_refl]).
destruct(YdsW after tx ct ce hp[codeRow]codeRow ltac:(lia)End(QcJ.tx_row_compatible _(or_intror Member)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
assert(Ib:Ysy mid bs)by(apply(YclJ sys mid bs Init Dmid);intros a Lo Fit;apply Older;[unfold sourceBase in Base;lia|lia]).
change(Ysy(Yl mid)bs)in Ib;rewrite<-E in Ib.
destruct(YcvH start sys mid mark after target tx M B At New E Key Mark Ts ltac:(unfold sourceBase in Base;lia))as(_&D&_&Keep).
assert(Ia:Ysy after bs)by(apply(YclJ mark after bs Ib D);intros a Lo Fit;apply Keep;[unfold sourceBase in Base;lia|lia]).
exists tx;split;[exact Ta|split].
- exists hp,c;split;[exact Ha|split;[exact Sc|split;[exact Rc|split;[exact Wc|lia]]]].
- split;[exists hp,item;exact(conj Ha(conj Slot(conj R Width)))|apply(YdsX after bs hp);[pose proof(proj1 Init);lia|lia|exact Ha|exact Ia]].
Qed.
End Qb43.
Module Qb44.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QgK QaX QG Qae.
Import SourceSemantics.
Import QeE QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QgU QbX Qgd Qay QTf QtX Qeq Qab Qez QaT QaYj QeE QcJ Qa0 QaoL Qd0 Qg9 Qau Qar Qb43 Qb3v Qck QMH QaRM Qa7 Qao.
Theorem YeoR {F}(start sys mid mark after second t:state 64 F)target lower bs pl rows n bo arr tx log builder:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->sourceBase<=w2n bs ->Ysy sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->Yl second=Yl after ->Ya2 second bs pl rows n bo arr tx log builder ->96<=w2n target ->w2n target+24<=w2n bs ->Ya second(strlit "addr")target ->evaluate(Yd5 8 "addr",second)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\Yf5 t tx(YD bs) /\Yb1 t bs tx.
Proof.
intros M Base At U S Time Low Init Floor New E Key Mark Frame G L Fit Addr Run.
destruct(YeoQ start sys mid mark after target lower bs M Base At U S Time Low Init Floor New E Key Mark)as(o&To&_&Acc&_).
destruct(YcvF start sys mid mark after target M Base At New E Key Mark)as(owner&hp&src&edge&Ma&_&Before&Span&Limit&Ts&H&Slot&Live&Later).
pose proof G as(h&_&_&Hg&Al&_&Bg&Tg&_&Tx&_).
change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx))in Tx;rewrite Frame in Tx;change(FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in Ts,To;injection Ts as<-;injection To as<-.
change(Yn(Yl second)h)in Hg;rewrite Frame in Hg;change(Yn after h)in Hg;unfold Yn in Hg;rewrite H in Hg;injection Hg as<-.
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Ma).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx));rewrite Frame;exact Tx).
assert(Hs:Yn second hp)by(change(Yn(Yl second)hp);rewrite Frame;exact H).
destruct(Y4K after second tx Frame Acc)as(h&item&Ptr&Si&Row&Width);unfold Yn in Ptr;rewrite Hs in Ptr;injection Ptr as<-.
assert(Src:Yao second tx 8 src)by(change(Yao(Yl second)tx 8 src);rewrite Frame;exact Slot).
assert(Ai:Yq item=src)by(pose proof(proj2 Si)as X;pose proof(proj2 Src)as Y;congruence).
destruct(YeoE second t tx hp item 8 "addr" target Ms Hs Al Limit Ts2 Si Row ltac:(rewrite Ai,Width;lia)Addr Run)as(stop&out&P&_&Grow&Aout&Wout&R).
destruct(Yd5h second t bs pl rows n bo arr tx log builder target Ms G L ltac:(lia)Addr Run)as(Gt&Keep).
assert(Sout:Yao t tx 8(Yq out)).
{ rewrite Aout;destruct Si as(D&V);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|unfold Yj in*;rewrite(Keep tx 72 _(or_intror(conj eq_refl eq_refl)));[exact V|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
set(codeRow:=Build_record_table 40 52 56 8).
assert(In:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow In ltac:(cbv[codeRow record_offset];lia))as(ct&ce&Code&Gap&End).
assert(Cs:YBE second tx ct ce codeRow)by(change(YBE(Yl second)tx ct ce codeRow);rewrite Frame;exact Code).
assert(Ls:YIs second edge src 20 24)by(change(YIs(Yl second)edge src 20 24);rewrite Frame;exact Live).
pose proof(YcaO second t tx hp src edge ct ce 20 24 codeRow "addr" target Ms Ts2 Hs ltac:(unfold sourceBase in Low;lia)Before Gap ltac:(lia)ltac:(cbv[codeRow record_offset];lia)Src Ls ltac:(unfold Ylf;lia)Span Cs Addr Run)as Ct.
assert(One:records_in_order t tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Ct|split|apply N.le_refl]).
destruct(YdsW t tx ct ce stop[codeRow]codeRow ltac:(lia)ltac:(lia) (QcJ.tx_row_compatible _(or_intror In)) (or_introl eq_refl)One)as(c&Sc&Rc&Wc&Lc).
destruct(YcvI start sys mid mark after second t target lower tx hp M Base At New E Key Mark Frame Addr Run Ts2 Hs U S Time)as(H0&Old).
destruct Floor as(h&Ph&Bound);unfold Yn in H0;rewrite Ph in H0;injection H0 as ->.
destruct(Old ltac:(unfold sourceBase in Low;lia))as(_&Dom&_&Mem).
assert(It:Ysy t bs)by(apply(YclJ sys t bs Init Dom);intros a Lo BoundA;apply Mem;[unfold sourceBase in Low;lia|lia]).
assert(Co:w2n(YD bs)+59<=w2n(Yq c))by lia.
split;[exact Gt|split;[exists stop,c;exact(conj P(conj Sc(conj Rc(conj Wc Co))))|split]].
- exists stop,out;exact(conj P(conj Sout(conj R(eq_trans Wout Width)))).
- apply(YdsX t bs stop);[pose proof(proj1 Init);lia|lia|exact P|exact It].
Qed.
End Qb44.
Module Qb45.
Import Qay QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qgj QgK QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU QgU QbX Qab Qay Qgd Qau Qfq Qa0 Qa7.
Import alignment.
Import QbC Qck QbJ QMH Qo4 Qr3 Qsa Qbl QyB Qxq QAn QcQ QaiV Qb44 Qeq QtX.
Theorem YeoS input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->Ysy sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya2 st bs pl rows n bo arr tx log builder/\Yf5 st tx(YD bs) /\Yb1 st bs tx/\exists result,Yl result=Yl last/\Yd5j sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial Floor;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd5k input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qxq.YcaQ start sys mid mark after target M(Yab _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycu2 _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:Ya2 second bs pl rows n bo arr tx log builder)by(change(Ya2(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd5h second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st target=memory sys target)by(exact(YdYy start sys mid mark after second st target lower tx h M(Yab _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
assert(Fsite:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YeoR start sys mid mark after second st target lower bs pl rows n bo arr tx log builder M(Yab _ _ _ D)Fsite U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Base Initial Floor Fresh Frame Addr Mark Entry Gs Low High SecondAddr Second)as(_&Cache&Indexes).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(conj Cache(conj Indexes(ex_intro _ result(conj Final Cont)))))))))))).
Qed.
End Qb45.
Module Qb46.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac QgU Qan Qgb Qag QbX Qab Qay Qgd Qau Qce Qfq Qa7.
Import alignment.
Import QbC Qck QbJ Qr3 Qsa QyB QhN QA5 QaiX QHY Qce Qb3z Qb3x Qb45.
Theorem YeoT input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->Ysy sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\YeoJ lookup bs pl rows n bo arr tx log builder/\Yd5i sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor BlockOrder.
destruct(YeoS input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor)as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&Cache&Ix&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(YeoL input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P(conj G(conj Cache Ix))Floor Addr Low ltac:(lia)Read End)as After.
destruct(YeoK last result bs pl rows n bo arr tx log builder Final After)as(Gr&Cr&Ir).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YZX start lookup next M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:Ya2 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd2z result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(YmX input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YdZ2 lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yl result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(YdZ0 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
pose proof(YeoH result lookup bs pl rows n bo arr tx log builder hp next Gr Ptr Hn(proj1 Span)Cr Ir Dom Byte(fun a _=>Keep a))as Both.
exact(conj(conj Gl Both)Done).
Qed.
End Qb46.
Module Qb47.
Import QaC QEw Qbs Qay QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qby Qgj QgK QbE QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qac QgU Qan Qby QbX QdT Qab Qay Qgd Qau Qce Qfq Qa7.
Import alignment.
Import QbC Qck QbJ Qr3 Qsa QR2 QLC QQa QQ5 Qce QdR Qa9 QahZ QaiZ QdT QjD Qb41 Qb46 Qb3z Qb3x QtX Qeq QaL Qbv.
Definition YeoU {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:= (Yam s bs pl rows n bo arr tx log builder msg fence first/\ Yf5 s tx(YD bs) /\Yb1 s bs tx) /\ (w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160)).
Theorem YeoV input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->Ysy sys bs ->YaK(w2n(YD bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yj wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys YhN wrapper/\ evaluate(YhN,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yal bs tx/\w2n YG<=w2n bs) /\Ya2 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Yc7 wrapper bs pl rows n bo arr tx log builder msg fence first/\YeoU wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YeoT input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(YmX input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof(proj1 Group)as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(YeoO lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
destruct(YeoK codefin ready bs pl rows n bo arr tx log builder Frame Fin)as(Gr&Cr&Ir).
destruct(Yd5s YHh YlY YhN ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdG _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y3a sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd5w start wrapper next M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YcxX input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
destruct(YdXG _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(YctR sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(YmY _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdZ4 start wrapper msg target lower M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yl ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y7u ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(Ycxc ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
split;[exact Active|split;[split;[exact(Ycxd wrapper bs pl rows n bo arr tx log builder msg hp first Active)|]|]].
- apply(YeoH ready wrapper bs pl rows n bo arr tx log builder hp next Gr Ptr Hn ltac:(lia)Cr Ir Dom Byte);intros a _ Fit;exact(Keep a Fit).
- pose proof(proj2 P1)as FirstSlot;pose proof(proj2 P2)as OtherSlot.
unfold Y8,Yj in*;rewrite FirstSlot,OtherSlot;cbn;lia.
Qed.
End Qb47.
Module Qb48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import QasP Qeg Qgq Qhl QaI Qbs Qao Qbb Qf1.
Import Qjc Qdd QaS Qfz Qbq ProtectedGlobal.
Definition YeoW:=YqS YM4(strlit "acct_new").
Lemma YeoX:arena_check YeoW(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Y28 {F} low:@Y7g(YaK low)F(Yh guestFn_acct_empty).
Proof.
refine(Yql _(Ytj low)_ _ _ YeoX).
exact(@YDk(YaK low)(Ytj low)F YM4(strlit "acct_new")(YbJD low)).
Qed.
Lemma Y27 {F}:@Y7g Yzy F(Yh guestFn_acct_empty).
Proof.
refine(Yql _ Y6C _ _ _ YeoX).
exact(@YDk Yzy Y6C F YM4(strlit "acct_new")YbkB).
Qed.
End Qb48.
Module Qb49.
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
Import QSO Qbf QcY QN QT QaW Qbm QaU QcK.
Local Opaque evaluate Yi guestAst.
Import Qb3s.
Theorem YeoY {F}(x z:state 64 F)f args b ls rt r(P:state 64 F->Prop)lower phrase leaf n:let call:=set_locals ls(dec_clock x)in mapped call -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall q u r z,phrase q=true ->reached b call q u ->evaluate(q,u)=(r,z) ->YaZ r ->lower<=clock z ->P u ->P z) -> (forall q g xs u child ll sh o t,leaf g=true ->reached b call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t) ->leaf f=false ->phrase_tree_check phrase leaf(S n)f=true ->QJ.entry_call x f args b ls rt ->evaluate(b,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z.
Proof.
intros call Mu Same Atom Terminal Base Pass(vs&Args&Look&Tick)Eval Flow Cut Live.
rewrite(proj1 Mu:code x=Yi)in Look.
cbn[phrase_tree_check]in Pass;rewrite Base in Pass.
destruct(arithmetic_reader 8 f)eqn:Read in Pass.
{ destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same call z Mu(Yb2 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live). }
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Eq _ _;subst p|discriminate Look].
assert(Plan:Yea b call P b).
{ refine(Y1B b call P _(phrase_tree_check phrase leaf n)b Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped b call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t Ms(YdA no_reads YhD a Good s t o(proj1 Ms)Run)D B Old).
- intros a name argv Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbI b call a s name argv body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Yeo8 b call P lower phrase leaf Mu Same Atom Terminal n _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped b call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow||contradiction.
Qed.
End Qb49.
Module QZH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPk QaU QJ QQ Qdu QjA QfD Qq9 Qfi QgI Qaa Qac QN QT QWs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvy Qb3s Qab Qaq QcK Qa2 ProtectedGlobal Qb48 QAU QdH Qb0l Qak.
Import QcQ Qbm Qhl QCc.
Definition YUO(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a") |_=>false end.
Lemma Y2L q:YUO q=true ->q=after_block_read.
Proof.
unfold YUO;repeat match goal with| |- context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro H;repeat rewrite Bool.andb_true_iff in H;decompose[and]H;repeat match goal with H0:bool_decide(_=_)=true|- _=>apply bool_decide_spec in H0;subst end;reflexivity.
Qed.
Definition account_leaf f:=existsb(fun k=>bool_decide(f=k))(map strlit["sk_make";"acct_empty"]).
Definition Yt3 q:=YUO q||YenK q.
Definition YeoZ q g:=account_leaf g=true \/(g=strlit "htab_set" /\exists tab,q=Ylh tab).
Example account_calls_checked:forallb(phrase_tree_check Yt3 account_leaf 6) (map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeoa f:Yyu f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->phrase_tree_check Yt3 account_leaf 6 f=true.
Proof.
intros Pass NC NB;pose proof account_calls_checked as Pos;rewrite List.forallb_forall in Pos;apply Pos.
unfold Yyu in Pass;apply existsb_exists in Pass as(g&In&E);apply bool_decide_spec in E;subst g.
cbn[map List.In]in In|-*;repeat destruct In as[<-|In];intuition congruence.
Qed.
Example empty_account_keys:forallb(fun key=>call_global_check key(preserves_key key 5)(Yh guestFn_acct_empty))dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeob {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->QJ.entry_call x(strlit "acct_empty")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG s msg in scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->scan z/\forall a,YiZ pl bo a ->memory z a=memory call a.
Proof.
intros M Enter call Eval Flow scan(Gr&Ix)Region Pl Bo.
destruct(YcN x z(strlit "acct_empty")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&Fit&End&_).
destruct(Y28(w2n h)call z _ M(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Eval I)as(top&Top&Grow).
destruct(Y27 call z _ M(ex_intro _ h(conj Ptr Al))Eval I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YX4 call z h v M Ptr Max Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
- refine(Yemg call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h top 48 ltac:(lia)ltac:(lia)ltac:(lia)M Gr Ix Region Ptr Top Align Grow _ D B(fun a Bound _=>Keep a ltac:(lia))).
intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbP k _(YbL k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 M)Eval).
- intros a[L|[_ Bound]];apply Keep;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Import Qb49.
Theorem Yeoc {F}(x z:state 64 F)lower site f args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->Yyu f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG s msg in scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg -> (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->scan u ->scan t/\forall a,YiZ pl bo a ->memory t a=memory u a) -> (forall q g xs u p loc sh o t,YeoZ q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->scan sub ->scan t/\forall a,YiZ pl bo a ->memory t a=memory sub a) ->scan z/\forall a,YiZ pl bo a ->memory z a=memory call a.
Proof.
intros M W NC NB Here Enter call Eval Flow Cut scan Init Region Pl Bo Witness Calls.
set(P:=fun s=>scan s/\forall a,YiZ pl bo a ->memory s a=memory call a).
assert(Non:account_leaf f=false).
{ unfold Yyu in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YeoY x z f args body ls rt r P lower Yt3 account_leaf 5 M _ _ _ Non(Yeoa f W NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros u t Mu E D B(Gr&Words).
split;[exact(Yy2 u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)D B Region Gr)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(Words a A).
- intros a u o t A At Run Out Time(Gr&Words);apply orb_true_iff in A as[A|A].
+apply Y2L in A;subst a.
destruct(Witness u o t At Run Out Time Gr)as(Next&Keep).
split;[exact Next|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
+destruct(YenL a A)as[tab ->].
destruct(YSq tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
assert(Gsub:scan(set_locals ll(dec_clock u))).
{ exact(Yy2 u(set_locals ll(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu eq_refl eq_refl eq_refl eq_refl Region Gr). }
destruct(Calls(Ylh tab)(strlit "htab_set")(YnY tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time Gsub)as(Next&Keep).
split;[|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
exact(Yy2 fin(set_locals(locals u)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl eq_refl Region Next).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time(Gr&Words).
assert(Next:scan t/\forall a,YiZ pl bo a ->memory t a=memory sub a).
{ destruct(decide(g=strlit "acct_empty"))as[->|Other].
- exact(Yeob u t xs p loc sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _(M:mapped call)At)En Run Out Gr Region Pl Bo).
- exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Gr). }
split;[exact(proj1 Next)|intros a A;exact(eq_trans(proj2 Next a A)(Words a A))].
Qed.
End QZH.
Module Q7y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3r QcQ Qb3s QSO Qdu QbD Qbf QcY Qaj Qab QJ Qaq QaW Qbm QaU Qgk QQ QG Qaf Qac Qbs Qae QcF QN QT QZH Qb48 QAU QPk QdH Qak Qa2 ProtectedGlobal QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition Y9w f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "ws_storage_root_of") ||bool_decide(f=strlit "acct_empty").
Example deployable_body_checked:Ye9 Yl5(phrase_tree_check YUO Y9w 7)deploy=true.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).
Definition Yeod(root:prog 64):=forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->registered z/\forall a,watch a ->memory z a=memory call a.
Definition Yeoe(root:prog 64):=Yeod root/\ (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->registered z/\forall a,watch a ->memory z a=memory x a).
Definition Yeof:=Yeod deploy.
Definition Yeog:=Yeoe deploy.
Theorem Yeoh(root:prog 64) (Checked:Ye9 Yl5(phrase_tree_check YUO Y9w 7)root=true) (Q:state 64 F->Prop)t rv: (forall s z h top,registered s ->table_heap_frame s z h top -> (memory z=memory s \/(reached root entry(Yh guestFn_acct_empty)s/\ exists v,evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) -> (forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->Q call ->Q z) -> (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yeoe root ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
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
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y9w f=true ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe&Reg&W).
unfold Y9w in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter||apply bool_decide_spec in Storage.
+destruct(Updates site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg)as(R&K).
split;[exact(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbI root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbI root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Y28(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top&Top&Grow).
destruct(Y27 call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YX4 call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbP k _(YbL k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(Yhp call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite<-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YUO q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->YaZ r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe&Reg&W);apply Y2L in Match;subst q.
destruct(Y4F x z r(YJ _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:Yea root entry P root).
{ apply(Y1B root entry P Yl5(phrase_tree_check YUO Y9w 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(YdA no_reads YhD p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbI root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(Yeo8 root entry P lower YUO Y9w M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia) (Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
Theorem Yeoi(root:prog 64) (Checked:Ye9 Yl5(phrase_tree_check YUO Y9w 7)root=true) (Q:state 64 F->Prop)t rv: (forall s z h top,registered s ->table_heap_frame s z h top ->Q s ->Q z) -> (forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->Q call ->Q z) -> (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yeoe root ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros Frame;apply(Yeoh root Checked Q t rv).
intros s z h top Reg Heap _;exact(Frame s z h top Reg Heap).
Qed.
End Registration.
End Q7y.
Module Qb4A.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qa7 Qar Qks Qeh QlK Qdr Q5K Qie QDN Qag QQ QT QJ QU Qae Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Import Q7V QaL Qawc Qct QEf.
Theorem Yeoj {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (forall x,YcJ key(Yav dst)x ->exists b n,YnK owns rows b n/\YA b n x) ->w2n key+Yav dst<=dimword 64 ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcV s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaC s hp dst ->Ydc s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuP segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YwV segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcV t top directory more records zones/\YpS hp segments records zones more records zones/\ YaC t top(YdN dst arrays) /\Ydc t top owns(YdN dst arrays::rows) /\ (forall r,List.In r(YdN dst arrays::rows) ->YuP more records zones r) /\ (forall b len a,YeE s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\ (forall b len a,YnK owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeE s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydc s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCL s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YnP s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,YcJ key(Yav dst)x ->exists b n,YnK protected rows b n/\YA b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YeFb s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=YwV segments hp top).
assert(Shape:more=segments \/(more=Yqg segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,YwV;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yp0 s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(Y0P s t hp top directory segments records zones dst(YdN dst arrays)Dir(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4A.
Module Qb4B.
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
Import Qau Qbh QeJ Qar Qfq QaL QaC QaT Qa7 QT QJ QaP Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq Qab QJ QaL Qar.
Open Scope N_scope.
Import Qbh QbA Qa7 QkZ Qie QBq Qoq Qwj.
Theorem Yeok {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:YcV s hp dir parts records zones ->YpS hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YBO s hp parts records zones msg -> (forall a,YA msg 176 a ->memory t a=memory s a) -> (forall warm,List.Forall2(YaU s msg)message_access_rows warm ->(forall r,List.In r warm ->Ybj s hp r) ->forall r,List.In r warm ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->YBO t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Fields Keep.
assert(Below:forall b len,YcI parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcI parts records zones b len ->YcI more rs zs b len).
{ intros b len R;exact(YZd hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom Fields)|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(Keep warm Bind(fun q J=>proj1(Items q J))r I)).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qb4B.
Module Q2C.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QHM QbS QIN QkZ QpU QeJ QeW QI0 QYd Qb4A.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qct Q57 Qfi Qb4B Qb3k Qj2.
Theorem Yeol(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->YemM s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaC t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeYd;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YemN s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaC s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcJ key(Yav item)x ->exists b len,YnK extended peers b len/\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yav item<=dimword 64)by congruence.
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YV8 t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
Qed.
Theorem Yeom(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->YemM s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Init In Supported Slot Fit Query T K V Run.
exact(proj2(Yeol track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M Init In Supported Slot Fit Query T K V Run)).
Qed.
Theorem Yeon(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof. intros regular base Cover Map Init In Offset;apply(Yeom track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover Map Init In(or_introl Offset)). Qed.
Theorem Yeoo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof. apply(Yeon true). Qed.
Theorem Yeop {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,regular b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V Run.
refine(proj1(Yeoo s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin Supported Slot Fit _ D K V Run)).
intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
Qed.
End Q2C.
Module Qb4C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC QaL Qbi Qhl QrW Qar Qau Qbh QZ Qa7 QaT QU QbA QaP.
Import lemmas.
Import QpU Qbi QrW Qg0 Qbk.
Theorem Yeoq {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:YZ s bs tx msg fence first owns ->List.In spec(block_rows++[YaJ]) ->Yj s bs(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybj s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybo s bs _ _ spec Block Member)as(pre&target&post&Old& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(pre++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(pre++target::tail)).
{ intros q I;exact(proj2(middle_members pre tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(YhR s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(pre++target::tail))by apply in_elt.
assert(Ne:Yq target<>Yq r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yq pre)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base&Width&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents Base Wide b len Seg)as(L&Size&Hi).
exact(Yk7 s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi(proj1(YfH _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End Qb4C.
Module Qb4D.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QHM QbS QIN QkZ QpU QeJ QeW QI0 QYd Qb4A.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4B Qb4C Qb3k Qj2.
Theorem Yeor(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaJ]) ->Yj s bs(record_offset br)=Word dst ->YemG s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeYd;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YemI s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime&Protected).
pose proof(Yeoq s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybj s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(YemH s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YV8 t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
Qed.
Theorem Yeos {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaJ]) ->Yj s bs(record_offset br)=Word dst ->YemG s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof. apply(Yeor true). Qed.
Theorem Yeot {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yiz s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Bin Tin Sz D S Row T K V Run.
refine(proj1(Yeos s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns(fun _ _ H=>H)M Init Bin D _ T K V Run)).
right;exists tr,src;auto.
Qed.
End Qb4D.
Module Qb4E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7y QcF QaQ Q2C Qb4D QYd QdZ QaC QbS Qat Qac QQ Qhl Qdo Qyk QaT Qbk Qa0 QJ Qaf Qaq QU QN QT Qar QdH Qak QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qb3i QCc Qjs QcB Qav.
Definition Yeou q:=match q with|Call _ f _|DecCall _ _ f _ _=>YJj f&&negb(read_mark q) |_=>false end.
Example deploy_reads_only:forallb(YaG Yeou Ycul)(functions guestAst)=true/\ excludes_site Yeou Ycul deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YWF(p:prog 64):=p=deploy \/p=Yh guestFn_get_account \/p=Yh guestFn_get_pre_state_account.
Lemma Y44 {F}(root:prog 64)(en u:state 64 F)key actual:YWF root ->code en=Yi ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygd YGd(fun _=>false)YJj Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaS _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(YenY root en key C ltac:(destruct Source as[->|[->| ->]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold YenJ in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcNe in Args;cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[YnY ?f]=>destruct(YBh x f _ _ _(YJ _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YV6]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem Yeov {F}(root:prog 64)(s u:state 64 F):YWF root ->code s=Yi ->reached root s setter u ->exists field holder tab key,(field=Qhl.Yti \/field=block_reads) /\ YEK u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygd YGd(fun _=>false)YJj Decl Parents root s u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaS _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:Ycui args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(Ycui args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold Ycui in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcNc ?f ?xs=true|- _=>rewrite(YcNe f xs H)in Enter;destruct(YBh caller f setter ls rt(YJ _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Definition Yeow {F}(en:state 64 F)bs tx msg fence first owns:=exists key(extra:word 64->N->Prop),Ya en(strlit "addr")key/\ YZ en bs tx msg fence first(fun b len=>owns b len \/extra b len) /\ Yca 20(fun b len=>owns b len \/extra b len)key.
Theorem Y9t {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:YWF root ->mapped en -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yeod en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched(arg&Addr&Operand)site f args x body ls rt r z ->At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbI root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yeov root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Effects:YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->YA b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[YEK YV6]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y44 root en call arg key Source(proj1 M)Addr Inside Key)as ->;destruct Operand as(Fit&Words).
exact(Yeon false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Build_record_table 8 20 24 32)dst arg(n2w 1)v owns Sub Mx Reg ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y44 root en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yeor false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YaJ dst arg(n2w 1)v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity)Slot(or_introl Operand)Dst Key Val Ev). }
destruct Effects as(Final&Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b&len&O&C);exact(Keep b len a O C).
Qed.
Theorem Yeox {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:mapped en -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yeof en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(Y9t deploy);left;reflexivity. Qed.
End Qb4E.
Module Qb4F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat Qhl Qar Qau Qa0 QbM Qcv Qae QZ Qa7 Qaa QaT QU QbA QaP.
Import lemmas.
Import Qbk.
Import pan_commonProps.
Import Qb3V QZG Qcy.
Theorem Yeoy {F}(s t:state 64 F)bs tx msg fence first owns bound(in_block:bool)row dst key value ret:YZ s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else row<>Ywo) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YRc s tx bound ->Yj t tx 16=Yj s tx 16 ->YRc t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YWB s t tx bound Seed D B Field);intros item Cell Ready.
exact(YemR s t bs tx msg fence first owns in_block row dst key value ret Ywo 1%nat item bound R Member eq_refl Diff Slot Cell(YaQ s bound item Ready)M T K V Run).
Qed.
Theorem Yeoz {F}(s t:state 64 F)bs tx msg fence first owns bound:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->YRc s tx bound ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->YRc t tx bound.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxEnd Seed D B Keep.
apply(YWB s t tx bound Seed D B).
- unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 s h bound q r Rq(YaQ s bound r Ready)).
change(Yj s tx 16=Word(Yq q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydn s bound r b len Ready Seg)as(L&H).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
Lemma YPX {F}(s:state 64 F)bs tx msg fence first owns bound hp:YZ s bs tx msg fence first owns ->Yn s hp ->YRc s tx bound ->YRc s tx hp.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_)Ptr(r&Slot&Ready).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(In:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Tx In)as(pre&q&post&Eq& (_&Field) &_).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(Yj s tx 16=Word(Yq q))in Field.
pose proof(Ya8 s h bound q r Rq(YaQ s bound r Ready)ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L&W&S&Min&K&N&O&End&C).
destruct Rq as(_&_&_&_&_&_&_&Top&_).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End Qb4F.
Module Qb4G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ QG Qab Qac QN QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qdo Qhl Qar Qau Qa0 QZ Qa7 Qaa QaT QU QbS QbA QaP.
Import lemmas.
Import Qbk.
Import QYd Qv4 Qdg.
Import pan_commonProps.
Import Qb3V QZG.
Theorem Yep0 {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:YZ s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) -> (if in_block then True else record_offset row<>32) ->Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->storage_before s tx fence ->Yj t tx 32=Yj s tx 32 ->storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab&TxName& (Dom&Field) &Root&Below&End)Preserve.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybo s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(YemR s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yq q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yq q);split;[rewrite(YDf s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold Yej,Yj in*.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
Import Q7y QcF QaQ QYd QdZ QaC QbS Qat Qac QQ Qhl Qdo QaT Qbk Qa0 QJ Qaq Qaa QU QN QT Qar QdH Qak QcK.
Import panLang.
Import Qb4E QaU.
Import Qb4F.
Theorem Yep1 {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:YWF root ->mapped en -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->forall site args x body ls rt r z,reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbB call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) -> (storage_before call tx fence/\YRc call tx bound) ->storage_before z tx fence/\YRc z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg(Storage&Account).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&_&Bl&TxFit&_).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len/\YA b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
destruct(Y9t root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_&Keep).
assert(Preserve:Yj z tx 32=Yj call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:Yj z tx 16=Yj call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbI _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yeov root en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof(proj1 Reg)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEK YV6]in Fields;destruct Fields as(G&_&Slot&Dst&K&Val).
- rewrite Ts in G;injection G as<-;split;[exact(Yep0 call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Storage Preserve)|].
exact(Yeoy call z bs tx msg fence first owns bound false(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as<-;split;[exact(Yep0 call z bs tx msg fence first owns true YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(Yeoy call z bs tx msg fence first owns bound true YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Account Acct).
Qed.
Theorem Yep2 {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:YWF root ->mapped en -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->forall site args x body ls rt r z,reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbB call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) -> (storage_before call tx fence/\YRc call tx fence) ->storage_before z tx fence/\YRc z tx fence.
Proof. exact(Yep1 root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qb4G.
Module Qb4H.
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
Import Qat Qcy Qcv Qau QbM QbC Qa0 QcJ Qar Qfq Qae QaT Qa7 QQ QT QJ QZ QaP QbW Qbi QaQ QaE Qiq Qdr Qbk QbA Qde Qj2 Qb3O QcF Qad Qb3Q.
Theorem Yep3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:mapped s ->Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log ->Ym1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IndexGap)Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YP)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcF s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YP b len Own Seg);unfold YU in Far;apply Write;lia. }
assert(Ix:YaC t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydn s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YemC s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yls s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(conj Packet IndexGap).
Qed.
Theorem Yep4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:mapped s ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->owns log YP -> (forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log ->YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Gr&Cat)Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(YW8 s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);apply Names;cbn;tauto.
- pose proof Gr as(h&os&fs&ws0&Ph&_&_&_&Tf&MF&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as<-.
refine(Yep3 s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop(proj1 Span)ltac:(lia)Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.
Import QZG Qv4 Qaa.
Theorem Yep5 {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:YZ s bs tx msg fence first owns ->Yn s hp ->owns log YP ->w2n log+YP<=w2n tx ->w2n cap<=w2n hp ->storage_before s tx fence ->YRc s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log ->storage_before t tx fence/\YRc t tx cap.
Proof.
intros(h&os&fs&ws&H&_&_&Bt&Tf&MF&Ff&Fh&_&_&_&Tx&_&Group&_)Ptr Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as<-;split.
- apply(YEh s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(YWB s t tx cap Account Dom Byte).
+unfold Yj;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
+intros item Field Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(Same:q=item).
{ apply(Ya8 s h cap q item Rq(YaQ s cap item Ready)).
change(Yj s tx 16=Word(Yq q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(Ydn s cap item b len Ready Seg);apply Write;unfold YU in Far;lia.
Qed.
End Qb4H.
Module QHZ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdo QZ QT QU Qav Qam QcB QdX QbJ Qab Qaf Qaq QJ QN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition journal_set_entry(p:prog 64):bool:=match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get") |_=>false end.
Local Definition Yep6(e:exp 64):bool:=match e with|panLang.Load One addr=>match addr with|Op asm.Add args=>match args with| [a;b]=>match a with|Var Global g=>match b with|Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16) |_=>false end|_=>false end|_=>false end|_=>false end|_=>false end.
Local Definition Yep7 key(e:exp 64):bool:=match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition Yep8(xs:list(exp 64)):bool:=match xs with[field;key;value]=>Yep6 field&&Yep7(strlit "addr")key&&Yep7(strlit "a")value|_=>false end.
Local Definition Yep9:=[Ybb(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition YepA(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "jset")&&negb(Yep8 xs) |_=>false end.
Local Definition YepB:=Eval vm_compute in call_closure 5000[](QdX.callees commit).
Local Definition YepC f:=existsb(fun k=>bool_decide(k=f))YepB.
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Example commit_jset_checked:forallb(Yrh journal_set_entry is_jset)(functions guestAst)=true/\ forallb(YaG(Yij journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij journal_set_entry(fun _=>false))(fun _=>true)commit=true/\ journal_set_entry commit=false/\journal_set_entry jset=true/\ forallb(YaG YepA YepC)(functions guestAst)=true/\ excludes_site YepA YepC commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_set_decl:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YepD e:Yep6 e=true ->e=Ybb(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[Yep6]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.
Local Lemma YepE key e:Yep7 key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.
Local Lemma YepF xs:Yep8 xs=true ->xs=Yep9.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[Yep8];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(YepD a Field),(YepE _ _ Key),(YepE _ _ Value).
reflexivity.
Qed.
Theorem Yzb {F}(en s:state 64 F)tx:code en=Yi ->reached commit en jset s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->exists tab key value,memaddrs s(tx+n2w 16)%w/\Yj s tx 16=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Ygd journal_set_entry(fun _=>false)is_jset Decl Parents commit en s jset Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaS YepA YepC Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=Yep9).
{ apply YepF;destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];cbn[YepA]in Good;apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Ybb(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcNi caller(strlit "ts")16 ptr E)as(holder&tab&T&Access&Cell& ->).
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
destruct(YfC key(eq_sym B))as(k& ->).
destruct(YfC value(eq_sym C))as(v& ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End QHZ.
Module QHn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qav QbE QaO QdX Qaf QJ QN.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation destroy:= (Yh guestFn_destroy_account).
Local Abbreviation account:= (Yh guestFn_set_account).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".
Local Definition journal_set_entry(p:prog 64):bool:=match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get") |_=>false end.
Local Definition outside_names:=Eval vm_compute in call_closure 5000[] (List.map strlit["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition YepG(e:exp 64):bool:=match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=match args with| [a] =>bool_decide(f=strlit "destroy_account")&&YepG a| [a;_] =>bool_decide(f=strlit "set_account")&&YepG a| [_;a;_] =>bool_decide(f=strlit "jset")&&YepG a|_=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=negb(journal_set_entry p)&&match p with|Seq a b=>framed addr a&&follows_addr a&&follows_addr b|If _ a b=>follows_addr a&&follows_addr b|Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b|DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b|Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args|Call(Some(_,Some _))_ _|While _ _=>false|_=>true end.
Local Definition YepH:=match jset with|DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b|_=>false end.
Local Example commit_key_checked:forallb(YaG journal_set_entry outside)(functions guestAst)=true/\ follows_addr commit=true/\follows_addr destroy=true/\follows_addr account=true/\ journal_set_entry jset=true/\YepH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example commit_key_declarations:FLOOKUP Yi(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\ FLOOKUP Yi(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\ FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions Yi evaluate.
Local Strategy opaque[outside].
Local Lemma YepI e:YepG e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[YepG].
intro E;apply bool_decide_spec in E;now subst.
Qed.
Local Lemma YepJ {F}(s:state 64 F)f args body ls rt w:code s=Yi ->forwarded f args=true ->Ya s addr w ->entry_call s f args body ls rt -> (body=jset/\Ya(set_locals ls(dec_clock s))key w) \/ (follows_addr body=true/\Ya(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr(vs&Args&Lookup&Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;apply YepI in Arg;subst;unfold Ya in Ptr;cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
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
Local Definition YepK {F} p(s:state 64 F)w:= (p=jset/\Ya s key w) \/ (follows_addr p=true/\Ya s addr w) \/excludes_site journal_set_entry outside p=true.
Local Lemma YepL {F} p(s:state 64 F)q u w:code s=Yi ->follows_addr p=true ->Ya s addr w ->child_run p s q u ->YepK q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold YepK.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y4s _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame&_) &Next).
right;left;split;[exact Next|].
unfold Ya;rewrite(Ybf _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst[[tag[n h]]|]]|];try discriminate Check;apply orb_true_iff in Check as[Outside|Forward].
all:try solve[right;right;eapply YeL;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(YepJ _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside&_) &_).
right;right;eapply YeL;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_&Keep) &Next).
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y4s _ _ _ _ Keep);exact Ptr.
Qed.
Theorem Yyw {F}(en s:state 64 F)w:code en=Yi ->Ya en addr w ->reached commit en jset s ->Ya s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->YepK p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(YJ _ _ Code _ _ Reach)as C.
destruct IH as[(-> &_)|[(Follow&Same)|Excluded]].
+right;right.
assert(Desc:YepH=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[YepH Yh guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside&Suffix);inversion Step;subst;[|exact Suffix].
eapply YeL;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+exact(YepL p u q v w C Follow Same Step).
+right;right;exact(YBS _ _(proj1 commit_key_checked)_ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_&Key)|[(Bad&_)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End QHn.
Module Q5v.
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
Import Qat Qau Qa0 Qar Qfq Qae QaC QaT Qa7 QU QQ QT QJ QZ QaP QbW QaE Qiq Qdr QcF QZG Qac Qab Q57 Qb4G Q2C QjV Qb4H QHZ QHn QkQ Qv4 QdZ QbS Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YRc s tx hp.
Theorem YepM {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->commit_rows t tx fence/\reg t/\forall b len a,owns b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap(Storage&hp&H&Account)Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
destruct(Yzb entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yyw entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Y0e commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yep4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(Yep5 s en bs tx msg fence first owns h log h(proj1 R)H Jown After(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty&Ready).
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:YemM en Ywo tab).
{ apply(YemQ en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as<-;lia. }
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(Yeol false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop Ywo tab key val v owns Base Me Ren Member Strong Field(proj1 Q)(proj2 Q)T K V Exec)as((hi&row&Hp&Address&New) &Rfin&Cells).
assert(Slots:forall i,i<=64 ->Yj fin tx i=Yj en tx i).
{ intros i Bound;unfold Yj;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(Yep0 en fin bs tx msg fence first owns false Ywo tab key val v(proj1 Ren)Member ltac:(discriminate)Field Me T K V Exec Empty(Slots 32 ltac:(lia))). }
split.
- change(commit_rows(Yl t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(Yj fin tx 16=Word(Yq row));rewrite Slots by lia;congruence.
- split;[exact(Ygs fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Q5v.
Module QEJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qag QdX QJ QN.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition transfer_table_bindings:=List.map strlit["bs";"ts";"sk_buf";"journal";"journal_cap"].
Local Definition YepN p:=call_closure 5000[](QdX.callees p).
Local Definition YepO:=Eval vm_compute in YepN commit.
Local Definition clear_names:=Eval vm_compute in YepN clear_storage.
Local Definition move_names:=Eval vm_compute in YepN move.
Local Definition YepP p allowed key:=forallb(Qag.entry_ok key allowed)(functions guestAst) &&keeps_key key allowed p.
Local Definition YepQ p(names:list funname):=forallb(YepP p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.
Local Example transfer_bindings_checked:YepQ commit YepO=true/\ YepQ clear_storage clear_names=true/\ YepQ move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi YepO clear_names move_names.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Local Lemma YepR {F}(en s:state 64 F)root site names key:YepQ root names=true ->code en=Yi ->reached root en site s ->List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold YepQ in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(Yaj _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.
Theorem Ynz {F}(en s:state 64 F)root site: (root=commit \/root=clear_storage \/root=move) ->code en=Yi ->reached root en site s ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C&D&M).
destruct Scope as[->|[->| ->]].
- exact(YepR en s commit site YepO key C Code Visit Key).
- exact(YepR en s clear_storage site clear_names key D Code Visit Key).
- exact(YepR en s move site move_names key M Code Visit Key).
Qed.
End QEJ.
Module Qb4I.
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
Import QaX QaN Qf1 Qae Qbs QaI QU Qaa QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ Qj2.
Import Qat QJI ProtectedGlobal Qa2 Qae QU Qaa QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QpU QaQ Q7p QCu QbL.
Example collision_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ytp)YrQ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YepS {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->empty_word s ->w2n msg+176<=w2n packet ->YZ s bs tx msg fence first owns ->Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->evaluate(Ytp,s)=(Some(panSem.Return rv),t) ->YZ t bs tx msg fence first owns/\ Ym1 t bs pl rows n bo arr tx log buf ws dir floor packet bytes/\ forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbP k _(YbL k 5)Ytp(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YXR ->scalar_field[]e).
{ intros d e I;cbn[YXR List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRi YXR s t packet rv Out Empty Fields Run)as(_&Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YXR List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yo in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YeD6 s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+refine(Yem9 s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+intros a Small;apply Keep;[lia|now left].
Qed.
End Qb4I.
Module Qb4J.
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
Import Qbt QDc QnG QaX QaN Qf1 Qak Qbs QaW QaI QcE QRu QZ QU Qac QQ QG QN QT QJ Qaf Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbw QGw QCu QbL QaB Qax Qli QvC QrZ.
Local Opaque YCM create_branch Ytp YdO YkY guestAst.
Lemma YepT {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.
Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,Yl v=Yl u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:Ya s(strlit "out")packet.
Theorem YepU(Q:state 64 F->Prop)t r: (forall u v,Yl v=Yl u ->Q u ->Q v) ->evaluate(create_branch,s)=(r,t) ->finishes r ->P s -> (forall ls rt mid val,let en:=set_locals ls(dec_clock s)in QJ.entry_call s(strlit "account_deployable")YEi(Yh guestFn_account_deployable)ls rt ->reached create_branch s(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->clock t<=clock mid ->P en ->P mid/\Q mid/\empty_word mid) -> (forall en mid val,reached create_branch s(Yh guestFn_process_create_message)en ->evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->clock t<=clock mid ->(forall ptr,Ya s(strlit "msg")ptr ->Ya en(strlit "msg")ptr) ->Q en ->P en ->P mid) -> (forall en mid val,reached create_branch s Ytp en ->Ya en(strlit "out")packet ->empty_word en ->evaluate(Ytp,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->P t/\(r=None ->Ya t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If YCM Ytp Skip)creation_call)in*.
assert(Split:exists vs pc ls rt val mid last,extra.OPT_MMAP(eval s)YEi=Some vs/\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=YcU s last(strlit "dep")).
{ destruct Good as[->|(v& ->)];[exact(Yhl _ _ _ _ _ _ _ Run)|exact(Ybd _ _ _ _ _ _ _ _ Run)]. }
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
assert(Enter:QJ.entry_call s(strlit "account_deployable")YEi(Yh guestFn_account_deployable)ls rt)by(exists vs;auto).
assert(At:reached create_branch s(Yh guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time(Frame s en eq_refl Initial))as(Ok&Between&Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If YCM Ytp Skip)after)by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If YCM Ytp Skip).
assert(Guard:exists w,eval after YCM=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after YCM)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v& ->)];discriminate Tail. }
destruct Guard as(w&G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then Ytp else Skip,after))by(exact(YepT after YCM w Ytp Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s Ytp after)by(pose proof(branch_run YCM Ytp Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(Ytp,after))as[[res|]z]eqn:Writes.
+injection Tail as<- <-;destruct Good as[Bad|(v&E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z(YcU s z(strlit "dep"))eq_refl(Collision after z v Here Oa Empty Writes Pa))|discriminate].
+exfalso;exact(Y9E Ytp eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v& ->)];[|exfalso;exact(YiI creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(Yqi _ _ _ _ _ Tail)as(args&b&env&sh&value&z&A&L&B& ->).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Call))D L)as ->.
set(child:=set_locals env(dec_clock after))in*.
assert(Here:reached create_branch s(Yh guestFn_process_create_message)child)by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(YAW _ _ _ _ _ Tail)))]).
pose proof(YaP _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,Ya s(strlit "msg")ptr ->Ya child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:Ya after(strlit "msg")ptr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(YJ _ _(proj1 M)_ _ Call)in Lookup.
destruct(Qbw.Yd8 _ _ _ _ _ _ _ _ D Lookup)as(m& -> &ChildLocal&_).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z(YcU s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep"))eq_refl(Create child z value Here B End ChildMsg(FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply Ycw;[discriminate|];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.
End Creation.
Lemma YepV {F}(s t:state 64 F)msg rv:Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->evaluate(YdO,s)=(Some(panSem.Return rv),t) ->eval s YMO=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 YrR),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YMO)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal Y1D(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y1D)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJJ s _ 24 v V)as(m&Ptr&Read);unfold Ya in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as<-.
rewrite Cell in Read;injection Read as<-;exact(eq_sym G).
Qed.
Theorem YepW {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):mapped s ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->evaluate(YdO,s)=(Some(panSem.Return rv),t) ->P s -> (forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->P mid/\(r=None ->Ya mid(strlit "out")packet)) -> (forall post,reached YdO s YkY post ->evaluate(YkY,post)=(Some(panSem.Return rv),t) ->Ya post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(YepV s t msg rv Msg Zero Run)as Guard.
set(sel:=If YMO create_branch YKX).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 YrR)in Whole;change(evaluate(Seq sel YkY,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl(or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached YdO s YkY mid)by(rewrite(proj2 YrR);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl(or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live&O).
exact(Results mid At Whole(O eq_refl)Live).
Qed.
End Qb4J.
Module QSP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG QY Qab QU Qbt Qw9 Qb3Y QaC QaQ QbS Qat QtL Qj2 QaP Qbs QJ QZ QiG QaI Qg2 QQ Qac QjV QT QjA Qb4I Qb4J QGw Q7p QbK QbL QaX.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydk bo arr)).
Definition YepX msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,let owns:=Yai base packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in((child=Yh guestFn_account_deployable/\seed en packet stop) \/ (child=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->(child=Yh guestFn_account_deployable ->bridge mid packet stop) /\registered mid/\forall a,watch a ->memory mid a=memory en a.
Theorem YepY msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop): (forall s t packet stop,Yl t=Yl s ->bridge s packet stop ->bridge t packet stop) ->mapped start ->empty_word start -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YepX msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,let owns:=Yai base packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YdO route msg packet ->reached QG.entry_call start YdO route ->evaluate(YdO,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) -> (forall ls rt,QJ.entry_call route(strlit "account_deployable")YEi(Yh guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->registered route ->registered last/\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s/\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T&W);split;[exact(Ygs u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdO route create_branch route).
{ rewrite(proj2 YrR);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(YepV route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yh guestFn_account_deployable/\seed en packet stop) \/(p=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=Yh guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T(Reg&W).
destruct(Calls en mid p v packet stop Kind ltac:(destruct Origin as(site&ls&ret&V&E&R&C&N&Hp&Path);exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To))))))))) (reached_trans _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next&R&K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(YepW route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(YepU route packet P Fr Mr Out(fun s=>bridge s packet stop)mid r(fun u v=>FrameBridge u v packet stop)Ev Good I _ _ _).
+intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live)as(Next&Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(YtF _ en z _(strlit "evm_empty") (YrK _ _ _ _ _(reached_trans _ _ _ _ _ _ Outer To)Empty)Ex).
+intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live)).
+intros en z v To Output E Ex((Tables&Catalog) &W).
destruct(YepS en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)as(T&C&K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output((Tables&Catalog) &W).
destruct(YemA post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T&C&K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.
End Creation.
End QSP.
Module Qdw.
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
Import Qat Qau Qfq QaT Qa7 QN QT QJ QaP QaE Qiq Qdr QcF Qab QHn.
Import panLang.
Import Qbs Qa8 QeB Qag QtL QjA QiG QaE QSP.
Definition YbC {F}(s:state 64 F)log:=FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)).
Definition YbV(bs tx log bo arr:word64)floor:=w2n bs+80<=w2n log/\w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\ w2n arr+128<=w2n tx/\w2n arr+128<=floor.
Lemma YepZ {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:Ylp bo arr pl rows n bs(fun x=>x=ws)s ->Yemq bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->YbC s log/\YbV bs tx log bo arr floor.
Proof.
intros(_&All)(_&_&_&_&Geo&Sk&J&_).
destruct(All ws eq_refl)as(_&idxJ&_);destruct idxJ as(idx&hp&key&j&owner&tab&_&Key&Log&Cap&_&After&End&Gap&_).
rewrite Sk in Key;injection Key as<-;rewrite J in Log;injection Log as<-.
destruct Geo as[Buf[BsLo Tail]KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold YbV;repeat split;lia].
Qed.
Definition YWR(p:prog 64):=keeps_key(strlit "journal")Ydu p=true/\ keeps_key(strlit "journal_cap")Ydu p=true.
Lemma Ymv {F} p(s:state 64 F)q t log:code s=Yi ->YWR p ->reached p s q t ->YbC s log ->YbC t log.
Proof.
intros C(J&Cap)At(Name&Limit);split.
- rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C J At));exact Name.
- rewrite(proj2(Yaj _ _(proj2(proj2 journal_globals_fixed))_ _ _ _ C Cap At));exact Limit.
Qed.
Lemma Yepa {F} p(s t:state 64 F)r log:code s=Yi ->YWR p ->evaluate(p,s)=(r,t) ->YbC s log ->YbC t log.
Proof.
intros C(J&Cap)Ev(Name&Limit);split.
- rewrite(Yap _ _(proj2(proj1 journal_globals_fixed))(p,s)C J _ _ Ev);exact Name.
- rewrite(Yap _ _(proj2(proj2 journal_globals_fixed))(p,s)C Cap _ _ Ev);exact Limit.
Qed.
End Qdw.
Module Q9M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qbs QQ ProtectedGlobal.
Import Qfd QaU QeR QfX QbL QaF QaA Qap Qaj Qef.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEH.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=YE s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s/\Yg1 s ev/\Yc7 s bs pl rows n bo arr tx log builder msg fence first.
Import QKH QrL Qcp Qat.
Theorem Yepb {F}(s t:state 64 F)ev rec op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=YaY s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ya6 z ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold Yxl in Static;destruct(Yf6 op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Yt1 p en z ev rec fuel r Static M Fr(YiC s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YiC z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yup entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiC u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Q9M.
Module Q9N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU QfX QaF QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEH QrL Qcp QarN.
Lemma Yepc {F}(s t:state 64 F)ev rec hp op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->Yn s hp ->w2n hp<=w2n Yy -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->Ya6 z ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YiC z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yup entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiC u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n Yy)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Theorem Yepd {F}(s t:state 64 F)ev rec hp b:95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(Yepc s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(Ye0v b(YaY s(n2w b))z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Q9N.
Module Qb4K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QaU QbL Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6 QKH QrL Qcp QyL QadW.
Theorem Yepe {F}(s t:state 64 F)ev rec hp r:mapped s ->YH ev ->Ya6 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YdBk,s)=(r,t) ->Yah r ->Ya6 t ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr(V&C&B&Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdBl,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBn s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBp s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)32/\evaluate(YdBm,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBo x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBq x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ya6 u ev rec).
{ split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Yt1 YdBm u z ev rec 2 r calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as(St&Keys&Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YiC z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yy)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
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
Import QT QN Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qfd Qac QeR Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6 QKH QrL Qcp Qb4K QadX Qdu Q2Y Qbf.
Definition Yepf {F}(origin x:state 64 F)ev rec(hp:word 64):=Ya6 x ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=w2n hp ->memory x a=memory origin a.
Lemma Yepg {F}(origin x y:state 64 F)ev rec hp:Yx y=Yx x ->Yepf origin x ev rec hp ->Yepf origin y ev rec hp.
Proof.
intros Same(S&K&W);split;[exact(YiC x y ev rec Same S)|split].
- intros k InK;rewrite(f_equal snd Same:globals y=globals x);exact(K k InK).
- intros a Low;rewrite(f_equal fst Same:memory y=memory x);exact(W a Low).
Qed.
Theorem Yeph {F}(s t:state 64 F)ev rec hp r:mapped s ->YH ev ->Yn s hp ->w2n hp<=w2n Yy ->Ya6 s ev rec ->evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaZ r ->Yepf s t ev rec hp.
Proof.
intros M Fr Hp Hi St Run Flow;set(root:=Yh guestFn_op_calldataload)in*.
set(P:=fun x=>Yepf s x ev rec hp).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Yepg s x y ev rec hp E)).
assert(Join:forall x y,P x ->Yepf x y ev rec hp ->P y).
{ intros x y(_&K&W)(Sy&Ky&Wy);exact(conj Sy(conj(fun k I=>eq_trans(Ky k I)(K k I))(fun a L=>eq_trans(Wy a L)(W a L)))). }
assert(Short:forall x y:state 64 F,Ye07 x ev rec y ->Yepf x y ev rec hp).
{ intros x y(S&K&W);split;[exact S|split;[exact K|intros a Low;apply W;change(w2n Yy)with scratchStart in Hi;lia]]. }
refine(YdBg root s P Move _ _ _ _ M root QadX.calldata_load_checked s r t(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+unfold ProofBatch0057.QadX.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:Yn x hp)by(unfold Yn;rewrite(proj1(proj2 L))by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(QadX.calldata_suffix_exits x z E)].
apply(Yepe x z ev rec hp(Some o)(path_mapped _ _ _ _ M At)Fr(proj1 L)Hx Hi E);destruct o;exact Good||contradiction.
+apply Short;exact(Yt1 q x z ev rec 2 out Chk(path_mapped _ _ _ _ M At)Fr(proj1 L)E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt out z At L Enter E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
refine(Yepg s x z ev rec hp _ L). exact(Yb2 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z out(proj1 Mx)E).
+refine(YpQ root s P Move YcP _ M 2 site f args Write Here).
intros site' g argv C H' x body ls rt out z At L Enter E Good.
apply(Join x z L),Short.
exact(YEu root s x ev rec M Fr site' g argv C H' x body ls rt out z At(conj(proj1 L)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter E Good).
Qed.
End Qb4L.
Module Q9Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QarP Qcp QrL Qfr Qb4L QwR Q9N Qad Qae.
Local Transparent dispatcher Yi.
Lemma Yepi: (exists cost,Yf6(n2w 53)dispatcher=Some(cost,Some(Yki(strlit "op_calldataload")))) /\ lookup_code Yi(strlit "op_calldataload") (@nil(panSem.v 64))=Some(Yh guestFn_op_calldataload,(FEMPTY,One)).
Proof.
split;[vm_compute;eexists;reflexivity|].
unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Yepj {F}(s t:state 64 F)ev rec hp:eval s Yar=Some(ValWord(n2w 53)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi;apply(Yepc s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r Run Good;set(en:=YaY s(n2w 53))in*;destruct Yepi as(Route&Look).
apply(YzH en z _ _ _(fun x=>Yepf s x ev rec hp)r Route Look eq_refl M(fun x y=>Yepg s x y ev rec hp));[|exact Run|exact Good].
intros t' out Body Flow;apply(Yeph(set_locals FEMPTY(dec_clock en))t' ev rec hp out M Fr Hp Hi St Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End Q9Y.
Module Qt8.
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
Import QT QN QJ Qom.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr6 QZ.
Import asm.
Import Qzs QlW QEN Qc2 QiN Qab QaU.
Local Abbreviation guard_body:=(Yh guestFn_require_not_static).
Definition Yepk:exp 64:=panLang.Load One(Op Add[YgT 112;panLang.Const(n2w 144)]).
Definition Yepl {F}(s:state 64 F)ev msg flag:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memaddrs s(ev+n2w 112)%w/\Yj s ev 112=panSem.Word msg/\ memaddrs s(msg+n2w 144)%w/\Yj s msg 144=panSem.Word flag/\flag<>n2w 0.
Lemma Yepm {F}(s:state 64 F)ev msg flag:Yepl s ev msg flag ->eval s Yepk=Some(ValWord flag).
Proof.
intros(Ev&D&M&Dm&Cell&NZ);pose proof(Ye1 s ev 112 msg Ev D M)as Read.
unfold Yepk;cbn[eval extra.OPT_MMAP];rewrite Read.
change(mem_load One(word_add msg(word_add(n2w 144)(n2w 0))) (memaddrs s)(memory s)(structs s)=Some(ValWord flag)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Ok|Bad];[unfold Yj in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma Yepn {F}(s:state 64 F)ev msg flag:Yepl s ev msg flag ->evaluate(guard_body,s)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 8))),empty_locals s) \/evaluate(guard_body,s)=(Some Error,s).
Proof.
intros S;pose proof(Yepm _ _ _ _ S)as Read;destruct S as(_&_&_&_&_&NZ).
assert(G:eval s(Cmp NotEqual Yepk(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
change guard_body with(Seq(If(Cmp NotEqual Yepk(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 8)))panLang.Skip)(panLang.Return(panLang.Const(n2w 0)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(eshapes s)(strlit "EvmErr"));[destruct(_&&_)%bool|];auto.
Qed.
Definition static_check:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma Yxk(f:mlstring)(body:prog 64):FLOOKUP Yi f=Some([],(body,One)) ->lookup_code Yi f([]:list(panSem.v 64))=Some(body,(FEMPTY,One)).
Proof. unfold lookup_code;intros Fn;rewrite Fn;repeat match goal with|-context[bool_decide ?P]=>let B:=fresh in assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. Qed.
Theorem Yepo {F}(s t:state 64 F)ev msg flag tail r:code s=Yi ->Yepl s ev msg flag ->evaluate(Seq static_check tail,s)=(r,t) ->Yah r ->r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Code Static Run Good;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn static_check)in Run;cbn[static_check evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:lookup_code Yi(strlit "require_not_static")([]:list(panSem.v 64))=Some(guard_body,(FEMPTY,One)))by(apply Yxk;vm_compute;reflexivity).
rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(Yepn(set_locals FEMPTY(dec_clock s))ev msg flag Static)as[R|R];rewrite R in Run;injection Run as<- <-;[split;reflexivity|contradiction].
Qed.
End Qt8.
Module Qb4M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QdO QZ Qaa QbL.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdO QlW QjF QaM Qbb.
Import asm.
Import lemmas.
Import Qad4 QaNY Qa1 Qbc Qc2 Qbn Qar4 QX1 QaP.
Lemma Yepp {F}(s t:state 64 F)ev rec parent base cap dst a e r:YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->w2n base<=w2n dst ->w2n dst+32<=w2n base+32*w2n cap ->eval s a=Some(ValWord dst) ->(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->YL6 s ev rec parent ->evaluate(panLang.Store a e,s)=(r,t) ->YL6 t ev rec parent/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word cap.
Proof.
intros Fr Fp Gap Above Ptr Cap Lo Hi A Width((Ev&C&Empty&Stack) &Bank&P)E.
destruct Stack as(b&h&c&fp&top&B&H&K&Size&Limit&Floor&Fit&T&FpKey&FL&FT&Top).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-.
destruct Bank as(b' &c' &top' &B&K&T' &Below&Apart).
rewrite Ptr in B;injection B as<-;rewrite Cap in K;injection K as<-;rewrite T in T';injection T' as<-.
destruct(YM8 a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
assert(Header:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;right;rewrite Yo by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia));auto].
split;[|split].
- split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
exists base,h,cap,fp,top;rewrite(Header 8 ltac:(lia)),(Header 16 ltac:(lia)),(Header 232 ltac:(lia)),Gl;repeat split;try assumption;lia.
- exists base,cap,top;rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia)),Gl;auto 7.
- apply(holds_local _(memory s)(memory t));[|exact P];intros addr In.
pose proof(YdyJ parent ev rec addr Fp Gap Above In);apply Keep;unfold Ymu;lia.
Qed.
Lemma Yepq {F}(s t:state 64 F)ev rec parent i j sp rv:mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YL6 s ev rec parent ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YL6 t ev rec parent.
Proof.
intros M Fr Fp Rec Above I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ybb(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Ye1 s ev k v Ev);[apply(Ycm s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybb(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybb(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybb(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdAe(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaT).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaT]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdAg s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdAf base sp i);set(pb:=YdAf base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdAe(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdAg s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRk _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRk _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcY _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcY _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdAh base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdAh base sp j cap ev Gap Size Lj)as(LoB&HiB).
assert(Bound:forall k,w2n k<w2n sp ->w2n(YdAf base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YdAf;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
destruct(Yepp s6 u ev rec parent base cap pa _ _ None Fr Fp Rec Above Ptr Cap LoA(Bound i Li)A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB)Live WriteA)as(Lu&Pu&Cu).
destruct(Ybl _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yepp u z ev rec parent base cap pb _ _ None Fr Fp Rec Above Pu Cu LoB(Bound j Lj)B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;exact Lz|discriminate End].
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
Import QT QN QU Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal Qad.
Import QaU QfX QaF QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMj Qbb Qa6 QaY Q0A Q2y Q2L Qag Qar4 QLv Qar5 QKE QCk.
Lemma Yepr {F}(s t:state 64 F)ev rec parent hp nbytes r:mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YL6 s ev rec parent ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->YL6 t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVD s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRs,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(YdyN(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(YdyN(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yh8 s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(Ydyz u t ev rec parent hp nbytes r(YI _ _ _ _ E M)Fr Fp Low Gap Above(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem Yeps {F} b(s t:state 64 F)ev rec parent hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YL6 s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YL6 t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtP b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybti b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
apply(Ydyv u t ev rec parent End);exact(Yepr en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem Yept {F}(s t:state 64 F)ev rec parent hp b:YdAr b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YL6 s ev rec parent ->evaluate(Yz,s)=(None,t) ->YL6 t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(Ydyx s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YL6 z ev rec parent).
{ intros z r Run Good;exact(Yeps b en z ev rec parent hp r(conj A B)eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ydyv u t ev rec parent(f_equal(@Yx _)End)).
exact(Ydyw entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qb4N.
Module Qb4O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import QTJ Qt8.
Definition Yepu:list N:=[85;93;240;245;255].
Definition Yepv(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma Yepw b:List.In b Yepu ->exists f tail,QTJ.routed_leaf b=Some(Yepv f) /\ lookup_code Yi f([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with| |- context[QTJ.routed_leaf 85]=>exists(strlit "op_sstore") | |- context[QTJ.routed_leaf 93]=>exists(strlit "op_tstore") | |- context[QTJ.routed_leaf 240]=>exists(strlit "op_create") | |- context[QTJ.routed_leaf 245]=>exists(strlit "op_create2") | |- context[QTJ.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply Yxk;vm_compute;reflexivity].
Qed.
Theorem Yepx {F} b(s t:state 64 F)ev msg flag r:List.In b Yepu ->Ya s(strlit "op")(n2w b) ->code s=Yi ->Yepl s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->Yah r ->r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Byte Op Code Static Run Good;destruct(Yepw b Byte)as(fn&tail&L&Fn).
unfold QTJ.routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s Op)as(_&Path&_);rewrite Path in Run.
unfold Yepv in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in*.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as<- <-;contradiction].
- destruct(Yepo en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as<- <-;destruct(Yepo en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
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
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import asm.
Import panLang.
Import Qam Qa5.
Import lemmas.
Import QbY QUx Qt8.
Local Opaque Yi evaluate dispatcher.
Lemma Yepy f args tail params b sh:FLOOKUP Yi f=Some(params,(b,sh)) ->Yd8f b ->Yd8f(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I||reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Lemma Yepz k sh e tail:Yd8f tail ->Yd8f(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I||reflexivity].
lazymatch goal with|-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.
Definition Yeq0(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma Yeq1 {F}(s t:state 64 F)r:code s=Yi ->evaluate(static_check,s)=(r,t) ->Yl t=Yl s/\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@YDy F _(fun x:state 64 F=>x)Yeq0 _ static_check ltac:(vm_compute;reflexivity)s t r C Run).
Unshelve.
intros f H;unfold Yeq0 in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP Yi(strlit "require_not_static")=Some([],(Yh guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exact(@YDy F _(fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_require_not_static)eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.
Lemma Yeq2 tail:Yd8f tail ->Yd8f(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(Yeq1 s u r C Guard)as(Same&Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _(Bad _ eq_refl))].
- assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yl u)(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.
Fixpoint rejection_check(fuel:nat)(p:prog 64):bool:=if Yd8h p then true else match fuel with O=>false|S d=>match p with|Dec _ _ _ tail=>rejection_check d tail|Seq(Call(Some(None,None))f args)tail=>if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)then rejection_check d tail else match FLOOKUP Yi f with Some(_,(b,_))=>rejection_check d b|None=>false end|_=>false end end.
Local Opaque Yd8h Yd8f.
Lemma Yeq3 fuel p:rejection_check fuel p=true ->Yd8f p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if Yd8h p then true else false)=true ->Yd8f p).
destruct(Yd8h p)eqn:First;[intros _;exact(Yd8i p First)|discriminate].
- cbn[rejection_check];destruct(Yd8h p)eqn:First;[intros _;exact(Yd8i p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply Yepz;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _*option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _&&_)%bool eqn:G.
+apply andb_true_iff in G as(Name&Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply Yeq2;now apply IH|discriminate Args].
+destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(Yepy _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.
Definition Yeq4(op:word 64):=match Yf6 op dispatcher with|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma Yeq5 {F}(s t:state 64 F)op r:Yeq4 op=true ->Ya s(strlit "op")op ->code s=Yi ->eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yl t=Yl s.
Proof.
intros Check Arg C Zero Run;unfold Yeq4 in Check;destruct(Yf6 op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(Yly _ _ _ R s Arg)as(_&Eq&_);rewrite Eq in Run.
pose proof(Yeq3 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End Qb4P.
Module Qb4Q.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qfd QfK Qak QbD Qaq Qac QeR Qaj Ql2 QmR QkO.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qbf Qau Q2Y Qql Qakk QyO.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yer x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:mapped start ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcQ root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbL k 7 f((proj1(forallb_forall _ _))Ks f(YCi f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YE;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd8o x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd8n(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd8m(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yde0 x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yde1(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(Yde2(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Lemma Yeq6(leaf:prog 64->bool)fuel:mapped start ->YH ev -> (forall p,leaf p=true ->Yea root start P p) ->forall p,Ye9(fun q=>leaf q||Yel(effect_function YcP fuel)q) (YFM(effect_function YcP fuel))p=true ->Yea root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>Yde3 x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(YdBg root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(YrG q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb2 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(YpQ root start P T YcP(indexed_stack_writer M Fr)M fuel site f args Write Here).
Qed.
End Regions.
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
Import QT QN Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak Qaq QaU QbL.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau Qql QyO QRJ Qos Qa3 Qb4Q QlN QgP Qe8.
Lemma Yeq7 {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:YsD f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yer z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YsD in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Ix).
set(cont:=set_var(strlit "masked")v(set_locals(locals s)z)).
assert(At:Yyp s cont(strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(Y1L s cont(strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(Yxb(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yo by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold YE;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qb4R.
Module QAD.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ QaU Qef.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau Qql QRJ Qos Qa3 QzO Qef Qb4Q Qb4R Qbf QMI.
Fixpoint leading_pops(p:prog 64):N:=match p with DecCall _ _ f _ q=>match YsD f with Some cost=>cost+leading_pops q|None=>0 end|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0|Dec _ _ _ q=>leading_pops q|_=>0 end.
Lemma Yeq8 {F}(s:state 64 F)ev:Yg1 s ev ->YcML s ev.
Proof. intros(base&h&cap&fp&top&_&H&C&Le&Sz&_);unfold YcML,Ybk;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P(s:state 64 F):=Yer s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma Yeq9 p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybk s ev 16<leading_pops p ->evaluate(p,s)=(r,t) ->Yah r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybk st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;pose proof(IHp en last o M Fr(YkF st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Tail Flow)as Out;match goal with|- P ?dst=>exact(YkF last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,st))as[o u]eqn:A in E;pose proof(YdA _(Yb2 3)a R st u o(proj1 M)A)as Same;pose proof(YI _ _ _ _ A M)as Mu;pose proof(Yde3 st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A)Live)as Lu;assert(H:Ybk u ev 16=Ybk st ev 16)by(unfold Ybk,Yj;now rewrite(f_equal fst Same:memory u=memory st));destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YsD m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yah o ->P u).
{ exact(Yeq7 site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:Yyp st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMP st cont m m0 l ev cost Price M Fr(proj1(proj1 Live)) (Yeq8 st ev(proj2(proj2(proj2(proj1 Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(YkF u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YI _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(YkF last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(YkF u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Flow))end.
Qed.
End Prefix.
End QAD.
Module Qb4S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QdO QZ Qaa QbL.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdO QlW QjF Qbb.
Import asm.
Import lemmas.
Import Qql QkD.
Lemma YeqA {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width((V&C&B&Stack) &G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YM8 a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YUa s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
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
Import QT QN Qcd Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam Qfd QfK QeR Qbm.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QadR QadT Qdu Qav Qcd.
Definition jump_body(conditional:bool):prog 64:=Yh(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>match frame_offset addr with Some w=>bool_decide(w=n2w 0) &&bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydx(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaG jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:Ye9(fun q=>jump_dest_write q||Yel(effect_function YcP 2)q)(YFM(effect_function YcP 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(YfK(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with|-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with|-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W&D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _|- _=>unfold frame_offset in A;repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import Qql Qb4S Qb4Q.
Theorem YeqB {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(Yeq6 _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YeqA x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr(YdJ x _ ev 0 Ev)_ Live E).
exact(YdBe jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qb4T.
Module Qb4U.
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
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 Q8w QtX QgN QTf Qbh Q7n Qe8 Qaji Qbv QakI Qakj Qbi Qds.
Lemma YeqC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yn s hp ->Yn t hp ->YeT s bs pl rows n bo arr tx log builder msg fence first -> (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->YeT t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P((Rt&Cache&Idx) &Handles)Keys D B Keep.
pose proof Rt as(h&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
unfold Yn in H;rewrite Pin in H;injection H as<-.
split;[split;[apply(YXc s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(Yddz s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j Off;unfold Y8;rewrite Keep;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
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
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QZ Qaa Qfd QfK QaU QeR QbL Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI Qbb Qa6.
Import QyL.
Example calldata_end_checked:Yel(effect_function YcP 2)YdBm=true.
Proof. vm_compute;reflexivity. Qed.
Import Qql Qb4U.
Theorem YeqD {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YdBk,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V&C&B&Stack) &Ix).
pose proof Ix as((G&_) &_).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdBl,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBn s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBp s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)32/\evaluate(YdBm,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBo x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBq x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yer u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(YeqC s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold Yn;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(YrG YdBm u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(Yde3 z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qb4V.
Module Qb4W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qfd QfK Qac QeR Qbm.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6.
Import QyL QaZ QadV QadT QVc Qdu QmO.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=YdBk)then true else false.
Local Definition data_leaf p:=chosen_calldata p||Yel(effect_function YcP 2)p.
Local Definition data_call:=YFM(effect_function YcP 2).
Lemma calldata_load_checked:Ye9 data_leaf data_call(Yh guestFn_op_calldataload)=true.
Proof.
cbn[Yh guestFn_op_calldataload body];apply YdBs;[vm_compute;reflexivity|apply YdBt].
- apply YdBr;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YdBu,YdBs;[vm_compute;reflexivity|].
change(Ye9 data_leaf data_call YdBk=true);apply YdBr;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdBk,s)<>(None,t).
Proof.
intro E;unfold YdBk in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YbUK _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUK _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya1 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUK _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yap1 p eq_refl u z3 E4)end.
Qed.
Import Qql Qb4V Qb4Q.
Theorem YeqE {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaZ r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=Yh guestFn_op_calldataload)in*.
refine(Yeq6 prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YeqD x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good||contradiction.
Qed.
End Qb4W.
Module Qb4X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QadU QadZ Qb4T Qb4W QarQ Qaks QYf Qql.
Theorem YeqF {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:YdC1 b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(YdeN s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(YdeK s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in*.
pose proof(YkF s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold YdC0 in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(Ye1M en z(n2w 53)(strlit "op_calldataload")(Yh guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YeqE entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkF en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye1M en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YeqB false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkF en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye1M en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YeqB true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkF en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb4X.
Module Qnh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qak QaU QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QYf Qql QAD Qa3.
Definition YeqG(p:prog 64):option(mlstring*list(exp 64)):=match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args)else None|_=>None end.
Lemma YeqH p f args:YeqG p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[YeqG];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with|-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate]end|match goal with|-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition YeqI(p:prog 64):N:=match YeqG p with Some(f,_)=>match FLOOKUP Yi f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma YeqJ {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:Ybk en ev 16<YeqI p ->mapped en ->YH ev ->Yer en ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,en)=(r,z) ->Yah r ->Yer z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold YeqI in Short;destruct(YeqG p)as[[f args]|]eqn:Shape;[apply YeqH in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->Yer u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(Yeq9 ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YkF en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YkF u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YkF u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count(p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>YeqI p end.
Lemma YeqK {F}p:forall(en z:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first,Ybk en ev 16<nested_operand_count p ->mapped en ->YH ev ->Yer en ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,en)=(r,z) ->Yah r ->Yer z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;try solve[eapply YeqJ;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr(YkF en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Tail Good)as Out.
eapply(YkF u);[reflexivity|exact Out].
Qed.
Definition YuE(op:word 64):N:=match Yf6 op dispatcher with Some(_,Some leaf)=>match YeqG leaf with Some(f,_)=>match FLOOKUP Yi f with|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem YeqL {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:Ybk s ev 16<YuE op ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold YuE in Short.
destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(YeqG leaf)as[[f args]|]eqn:Name;[apply YeqH in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(YdeK s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=YaY s op)in*.
destruct(Yly _ _ _ Route en eq_refl)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->Yer u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases(Ybk s ev 16)(leading_pops p))as[Direct|Rest].
- exact(Yeq9 ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(YkF s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Direct Body).
- assert(Forward:Ybk s ev 16<nested_operand_count p)by lia;exact(YeqK p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr(YkF s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(YkF u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(YkF u);[reflexivity|exact(Kept Good)].
Qed.
End Qnh.
Module Qb4Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QAD Qnh Qcp QRJ Qos Qa3 QQ QG Qab Qbf Qaj QJ QT QN Qao QaU Qbd Qak Qaq QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya6 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,YsD f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,P s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Local Lemma Same(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)). Qed.
Lemma YeqM p:forall(s t:state 64 F)r,mapped s ->YH ev ->P s ->Ybk s ev 16<leading_pops p ->evaluate(p,s)=(r,t) ->Yah r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybk st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as<- <-;contradiction];destruct(bool_decide _)in E;[|injection E as<- <-;contradiction];lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as<- <-;pose proof(IHp en last o M Fr(Same st en eq_refl Live)Short Tail Flow)as Out;match goal with|- P ?dst=>exact(Same last dst eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,st))as[o u]eqn:A in E;pose proof(YdA _(Yb2 3)a R st u o(proj1 M)A)as Eq;pose proof(YI _ _ _ _ A M)as Mu;pose proof(Data st u Eq Live)as Lu;assert(H:Ybk u ev 16=Ybk st ev 16)by(unfold Ybk,Yj;now rewrite(f_equal fst Eq:memory u=memory st));destruct o;[injection E as<- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(YsD m0)as[cost|]eqn:Price in Short;[|lia].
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
assert(At:Yyp st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YcMP st cont m m0 l ev cost Price M Fr(proj1(Stack st Live)) (Yeq8 st ev(proj2(proj2(proj2(Stack st Live)))))At)as(_&_&Height&_).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as<- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YI _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with|- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl(Kept Flow))end.
Qed.
Lemma YeqN(en z:state 64 F)p r:Ybk en ev 16<YeqI p ->mapped en ->YH ev ->P en ->evaluate(p,en)=(r,z) ->Yah r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold YeqI in Short;destruct(YeqG p)as[[f args]|]eqn:Shape;[apply YeqH in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->P u)by(exact(YeqM p entry u _ M Fr(Same en entry eq_refl Live)Short Body)).
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma YeqO p:forall(en z:state 64 F)r,Ybk en ev 16<nested_operand_count p ->mapped en ->YH ev ->P en ->evaluate(p,en)=(r,z) ->Yah r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;try solve[eapply YeqN;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as<- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as<- <-.
pose proof(IHp entry u o Short M Fr(Same en entry eq_refl Live)Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem YeqP(s t:state 64 F)op r:Ybk s ev 16<YuE op ->Ya s(strlit "op")op ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold YuE in Short.
destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(YeqG leaf)as[[f args]|]eqn:Name;[apply YeqH in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(Yly _ _ _ Route s Op)as(_&Path&_);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as<- <-;contradiction].
assert(Code:code s=Yi)by exact(proj1 M);pose proof(Yak _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as<- <-;contradiction. }
assert(Kept:Yah(Some o) ->P u).
{ destruct(N.lt_ge_cases(Ybk s ev 16)(leading_pops p))as[Direct|Rest].
- exact(YeqM p entry u _ M Fr(Same s entry eq_refl Live)Direct Body).
- assert(Forward:Ybk s ev 16<nested_operand_count p)by lia;exact(YeqO p entry u _ Forward M Fr(Same s entry eq_refl Live)Body). }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as<- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End Qb4Y.
Module QgD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak Qaq QaU QbL QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qdu Qau QRJ Qa3 Qb4Q QlN QgP Qb4Y QKH QYL QQC QrL Qnh.
Lemma YeqQ {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:YsD f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,YRY origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YRY origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold YsD in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(YEu site s origin ev rec M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs&Args&Look&_);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev&Cur&Empty&St) &Keys&Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(Yxb(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yo by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold YE;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
Definition Ysj {F}(s:state 64 F)(op:word 8):=exists ev,YE s ev/\Ybk s ev 16<YuE(w2w op).
Theorem YeqR {F}(s t:state 64 F)ev rec(op:word 8):Ysj s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other&Active&Short)Fetch M Fr Low Gap St.
unfold YE in Active;rewrite(proj1 St)in Active;injection Active as<-.
apply(Ye1E s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaY s(w2w op))in*.
refine(YeqP ev rec(fun x=>YRY s x ev rec) (fun x H=>proj1 H) (fun x y=>Ye17 s x y ev rec)_ en z(w2w op)r Short eq_refl M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
intros site x;exact(YeqQ s site x ev rec).
Qed.
End QgD.
Module Qb4Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QadZ QarQ QYf Qql Qb4X QarF QarL.
Definition YeqS b:=((b=?231)||(b=?232))||YdC0 b.
Theorem YeqT {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:YeqS b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(YeqF s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold YdC1;now rewrite Old)Fetch M Fr Low Gap Live Call)].
apply(YdeK s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in*.
pose proof(YkF s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(Ye1M en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye0U entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkF en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(Ye1M en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(Ye0s entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(YkF en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qb4Z.
Module Qb4a.
Import Base.
Import words.
Import Qnh Qb4Z QvS Qbd.
Open Scope N_scope.
  Definition check_operands:list nat:= [4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition YeqU(b:N):bool:=if List.existsb(Nat.eqb(N.to_nat b))check_operands then(0<? YuE(n2w b)) ||YeqS b|| (b=?71) || (b=?74)else YeqS b||YdBb b.
Example empty_operand_alphabet:forallb(fun i=>YeqU(N.of_nat i))YAJ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeqV(b:word 8):YuE(w2w b)=0 ->YeqS(w2n b)=false ->YdBb(w2n b)=false ->w2n b=71 \/w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold YeqU in All;change(YuE(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _)in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold YAJ;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb4a.
Module Qb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaG QaI QJ Qaf Qa5 FrameIterationWork Qb8 QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qfd Qao Qac Qr8 QbU FrameIterationWork QaB QL2 Qaj QeR.
Import Parameters.
Import Qcp QrL Q9M Q9N Qad Qae QQC QwR Q9Y QEy.
Definition Ycp {F}(s:state 64 F):=exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya6 s ev rec.
Definition YeqW(op:word 8):=Yxl YcP 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=YGu conditional) \/exists exchange,w2n op=YMk exchange.
Import Qam QYL Qt8 Qb4O Qb4P.
Definition Ysw {F}(s:state 64 F)(op:word 8):= (Yeq4(w2w op)=true/\eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0))) \/ (List.In(w2n op)Yepu/\exists owner msg flag,Yepl s owner msg flag).
Import QgD.
Definition Ye5 {F}(s:state 64 F)(op:word 8):=YeqW op \/Ysw s op \/Ysj s op.
Import Qb4a Qb4Z Qnh QvS QCk QadZ Qa3.
Theorem YeqX {F}(s:state 64 F)(op:word 8)ev: ~Ye5 s op ->YE s ev ->YuE(w2w op)<=Ybk s ev 16/\ (Ybk s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:YuE(w2w op)<=Ybk s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:YuE(w2w op)=0)by lia.
destruct(YeqS(w2n op))eqn:E.
- unfold YeqS,YdC0 in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold YeqW.
destruct E as[[A|A]|[[A|A]|A]].
+right;right;right;right;right;exists false;exact A.
+right;right;right;right;right;exists true;exact A.
+right;right;right;left;exact A.
+right;right;right;right;left;exists false;exact A.
+right;right;right;right;left;exists true;exact A.
- destruct(YdBb(w2n op))eqn:S.
+exfalso;apply No;left;unfold YdBb,YdAr in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold YeqW;tauto.
+destruct(YeqV op P E S)as[A|A];cbn;auto.
Qed.
Lemma YeqY {F}(s t:state 64 F)ev rec(op:word 8):Ysw s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(Ye1E s t ev rec(w2w op)Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:Yl z=Yl s).
{ destruct Check as[(Pop&Zero)|(Byte&owner&msg&flag&Static)].
- exact(Yeq5(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(Yepx(w2n op)(YaY s(w2w op))z owner msg flag r Byte eq_refl(proj1 M)Static Run Good)). }
apply(Ye17 s s z ev rec);[exact(f_equal(@Yx F)Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.
Theorem YGE {F}(a out:state 64 F)ev rec hp(op:word 8):Ye5 a op ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 a ev rec ->Yn a hp ->w2n hp<=w2n Yy ->evaluate(Yz,a)=(None,out) ->Ya6 out ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\ forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional&Byte)|(exchange&Byte)]]]]]|[Early|Short]].
- destruct(Yepb a out ev rec(w2w op)3 Static Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- exact(Yepd a out ev rec hp(w2n op)Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(Ye1F a out ev rec(w2n op)Range Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(Yepj a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye1L conditional a out ev rec Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Ye1S exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- destruct(YeqY a out ev rec op Early Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- destruct(YeqR a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S&K&W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
Qed.
Theorem YeqZ {F}(s t:state 64 F)rv lower(G:state 64 F->Prop):let L:=fun u=>G u/\Ycp u in mapped s ->L s ->(forall x y,Yl y=Yl x ->G x ->G y) -> (forall x,G x ->exists hp,Yn x hp/\w2n hp<=w2n Yy) -> (forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yn x hp -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) -> (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya6(Yl y)ev rec);now rewrite E]]]]. }
apply(YdAZ L G s t rv lower Lf Gf Start(proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(YbMV driver s x y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- destruct(Finish _ _ Site Done End Time(Lf _ _ Frame Before))as(R& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+intro On;destruct(Ye8 _ On)as(w&Guard&Pos&_).
pose proof(Ycw x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybg(YaX x)pc)in*.
pose proof(Lf x a eq_refl Before)as La;destruct(YTW a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(Ye5 a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St). destruct(Heap a Ga)as(hp&H&Max).
assert(Lift:Ya6 out ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YGE a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S&K&W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qb9.
Module Q6K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaI QJ Qaf Qa5 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qac FrameIterationWork QaB.
Import Parameters.
Import QdQ QyR QqU QgB Ql3 QaZ Qge Qer QNM Qn6 Qam Qag Qcw QaU Qyy Qkc QcF QjV Qbs Qae QaW.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yeqa(s t:state 64 F):=reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Lemma Yeqb(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YoN,s)=(None,t) ->Yeqa s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoN=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(YoN,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YNJ _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition Yeqc(s:state 64 F)lower:= (forall ep,evaluate(QdQ.epilogue_call,s)=(None,ep) ->eval s(Ybb(strlit "ev")160)<>Some(ValWord(n2w 0)) -> ~(exists w,eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->lower<=clock ep ->Yeqa s ep) /\ (forall en res z,reached Ybq s Qcw.finish_body en ->Yah res ->evaluate(Qcw.finish_body,en)=(res,z) ->lower<=clock z ->Yeqa en z) /\ (forall h last exn,reached Ybq s YxA h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->evaluate(YxA,h)=(None,last) ->lower<=clock last ->Yeqa h last).
Theorem Yeqd(s t:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybq,s)=(None,t) ->lower<=clock t ->Yeqc s lower ->Yeqa s t.
Proof.
intros M Owned Room Done Exec Cut(Rollback&Finish&Catch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,Yeqa x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached Ybq s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(YaP _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s YzZ=Some(ValWord(n2w 1)))by(cbn[YzZ Ybq YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybq s YHO s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If YzZ YHO panLang.Skip)s YHO s);exact(branch_run _ _ _ _ _ On). }
change(evaluate(If YzZ YHO panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(Ya1 _ _ _ _ Run)as(x&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya1 _ _ _ _ Rest)as(ep&Epi&Choice).
assert(E:G ep).
{ destruct(classic(eval s(Ybb(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep(YdC9 s ep C Clean Epi)L).
- destruct(classic(exists w,eval s(Ybb(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w&Snap&Count)|Changes].
+exact(Transfer s ep(YdCO s ep w C Snap Count Epi)L).
+apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached Ybq s YWy ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold YWy in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep YlE)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run YlE YoN Yf8 ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(Yeqb ep t(path_mapped _ _ _ _ M Path)Owned Room Choice)E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(YbMR _ _ _ _ _ _ _ _ Arm Choice)as(v&u& [= <-] &Invoke&Body& ->).
destruct(YdC8 _ _ _ _(YJ _ _ C _ _ Invoke)Invoke Body)as(en&Here&Entry& [(rv&z&Ret&Exit)|(exn&z&Throw&h&last&Caught&H&Err&Hand&End)]).
+apply(Transfer z(YcU ep u(strlit "err2"))Exit).
exact(Pass en z(Finish en(Some(panSem.Return rv))z Here Logic.I Ret(Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+apply(Transfer last(YcU ep u(strlit "err2"))End).
apply(Pass h last(Catch h last exn Caught Err Hand(Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en(Some(Exception(strlit "EvmErr")exn))z Here eq_refl Throw(Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Q6K.
Module Qb4b.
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
Import Qau Qa0 Qar Qfq Qae QaL QaT Qa7 QQ QT QJ QZ QaP QbW Qks Qeh Qbi Qiq Qdr Qbk QbA Qde Qeo Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq Qey QQ Qab QJ QaL Qar Qae.
Open Scope N_scope.
Import Qbi Qbk QbA Qde Qa0 Qa7 QpU QkZ Qj2 Qaz5 Qey QayF Qks Qeh Qeo.
Theorem Yeqe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:mapped s ->Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHg s bs tx msg fence first hp old fresh warm owns -> (forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s -> (forall parts records zones,YcV s hp dir parts records zones ->YwS dir records zones floor ->forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->w2n arr+128<=w2n(Yq ix) ->forall b len,YV ix b len ->forall a,YA b len a ->memory t a=memory s a) ->Ym1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway) (Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybj s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }
pose proof(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact(Yls s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeLh s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Cold;right;left.
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(YeLh s t hp top index Ready Grow Dom Byte(fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem Yeqf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:mapped s ->Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHg s bs tx msg fence first hp old fresh warm owns -> (forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s -> (forall parts records zones,YcV s hp dir parts records zones ->forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->forall a,YA b len a ->memory t a=memory s a) ->Ym1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(Yeqe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm M Cat L Keep Stop Grow Accounts Key Dom Byte(fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem Yeqg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:mapped s ->Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHg s bs tx msg fence first hp old fresh warm owns -> (forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a) -> (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall parts records zones,YcV s hp dir parts records zones ->forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->forall a,YA b len a ->memory t a=memory s a) ->Ym1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(Yeqf s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Pieces Ix).
unfold Yn;rewrite Keys;exact(proj1 Layout).
Qed.
End Qb4b.
Module Qb4c.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb4b QcF QVq Qaz5 QaL Qbi Qdr Qeh Qae QbM Qau QbW Qad QQ Qey QaP Qar Qbh Qbk Qa0 QaC Qao.
Open Scope N_scope.
Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:= (List.Forall2(YaU s bs)(block_rows++[YaJ])os/\ List.Forall2(YaU s tx)tx_rows fs/\List.Forall2(YaU s msg)message_access_rows warm).
Definition Yeqh(a:word 64):= (exists os fs warm,bound os fs warm/\w2n bs+80<=w2n hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\Ydc s hp owns((os++fs)++warm) /\ YiD bs tx msg((os++fs)++warm)a) \/ (exists parts records zones b len,YcV s hp dir parts records zones/\ YeE s hp dir parts records zones b len/\YA b len a) \/ (exists ix b len,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) /\ YaC s hp ix/\YV ix b len/\YA b len a).
Lemma Yeqi a:Yeqh a ->w2n a+8<=w2n hp.
Proof.
intros[(os&fs&ws&_&B&T&H&Group&Cell)|[(ps&rs&zs&b&len&D&P&C)|(ix&b&len&Name&R&S&C)]].
- destruct Cell as[C|[C|[C|(r&b&len&In&S&C)]]];unfold YA in C;try lia.
destruct(proj1 Group r In)as((Low&_&Str&Ready) &_).
pose proof(YcF _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(YnP _ _ _ _ _ _ D b len P);unfold YA in C;lia.
- pose proof(Ydn s hp ix b len R S);unfold YA in C;lia.
Qed.
Theorem Yeqj(t:state 64 F)pl rows n bo arr log buf ws floor packet bytes top:mapped s ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yeqh a ->memory t a=memory s a) ->YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Group&Catalog)Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h&os&fs&warm&L).
assert(H:Yn s h)by exact(proj1 L).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
change(YHg s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
assert(W:forall os fs warm,bound os fs warm ->Ydc s hp owns((os++fs)++warm) ->forall a,YiD bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat(split;[lia|]);exact(conj G C). }
split.
- destruct(YAc s bs tx msg fence first hp owns Group H)as(os' &fs' &w' &B&T&A&Gr' &Recover).
exact(Recover t top Stop Al Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(W _ _ _(conj B(conj T A))Gr')).
- refine(Yeqf s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm M Catalog L _ Stop(proj1 Grow) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yaf false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[B|[T|[Msg|(r&b&len&In&S&C)]]];apply(W _ _ _(conj Block(conj Tx Warm))Gr);unfold YiD;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qb4c.
Module Qvm.
Import Qde Qbk.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa0 Qa7 Qar QbA Qde QaL QaC Qbi Qbb.
Lemma YkT bs pl rows n bo arr tx log builder msg_fence first:YS bs pl rows n bo arr tx log builder msg_fence first(n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma Yeqk {F}(s:state 64 F)hp r(bs:word 64)base len:Ybj s hp r ->YV r base len ->YU(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base&Width&Wide&Rep)Seg Sep.
destruct(YcF s hp _ _ _ _ Rep Base Wide base len Seg)as(Low&Pos&_).
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma Yeql {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Yls s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(YkT bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(Yeqk s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End Qvm.
Module Qb4d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb4b QcF Qvm QVq Qey Qaz5 Qa7 QaP Qeo Qdr QQ Qad QaQ Qae Qab Qao Qeh QbM Qbi QbW QaL Qar.
Open Scope N_scope.
Theorem Yeqm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:mapped s ->YbB s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,lo<=w2n a ->w2n a+8<=w2n Yy ->memory t a=memory s a) ->YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(G&Cat)Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp&old&fresh&warm&L).
change(YHg s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,Ydc s hp owns items ->forall a,YiD bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YA in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yeqk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base&_&Str&Live).
pose proof(YcF s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:YZ s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(YAc s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yeqe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yaf false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs D Floors b len Piece a C.
pose proof(YnP _ _ _ _ _ _ D b len Piece);destruct D as(_&_&_&_&_&Lists).
pose proof(Yvq s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold YA in C;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydn s hp ix b len Ready Seg).
apply Words;unfold YA in C;lia.
Qed.
End Qb4d.
Module Qb4e.
Import Base.
Import words.
Import string.
Import mlstring.
Import QeR Qfd.
Open Scope N_scope.
Definition blob_effect f:=YcP f||bool_decide(f=strlit "calculate_blob_gas_price").
Example Yeqn:Yxl blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb4e.
Module QqN.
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
Import QT QN QJ Q09 Qom.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qus QzU Qa9L.
Fixpoint primitive_evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>primitive_evm_error_free allow a&&primitive_evm_error_free allow b|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f|panLang.Call _ _ _=>false|DecCall _ _ f _ q=>allow f&&primitive_evm_error_free allow q|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr")) |panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true|_=>nonthrowing_loop_code p end.
Lemma Yk2 {F} allow: (forall f,allow f=true ->@YbNh F f) ->forall p,primitive_evm_error_free allow p=true ->@YEe F p.
Proof.
intros Env p;induction p;intro B;cbn[primitive_evm_error_free]in B.
all:try solve[intros s t err C;exact(YbNb(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply YbNe;auto|apply YbNg;auto|apply YbNm|apply YbNn].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNd;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNf;auto].
all:try solve[apply YbNl;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNi;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YbNj;auto|apply YbNk;auto].
Qed.
Fixpoint primitive_evm_safe_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yi name with|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma YkB {F} fuel name:primitive_evm_safe_callee fuel name=true ->@YbNh F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[primitive_evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(Yk2 _(fun f=>IH f)b H).
Qed.
Import QxA.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)Ysu=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeqo {F}:@YEe F Ysu.
Proof. exact(Yk2 _(YkB 11)_ blob_cannot_raise_evm). Qed.
End QqN.
Module QgM.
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
Import Qak QU QJ QT QN Qab QCi Q35 QB4 QdA Qbd QaF FrameIterationWork QfE.
Local Opaque evaluate Yi.
Lemma Yeqp {F} root(start s z:state 64 F)op ret:op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yh(Yax op))en/\ Yl en=Yl s/\evaluate(Yh(Yax op),en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Yf6(n2w op)dispatcher=Some(n,Some(handler_leaf(Y0G op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YGI _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yly _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yre _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(Y0G op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(Yd8p _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(Y0G op)[](Yh(Yax op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma Yeqq {F} kind f args(s t:state 64 F) :evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma Yix {F} root(start s t:state 64 F)op:code s=Yi ->reached root start Yz s ->eval s Yar=Some(ValWord op) ->evaluate(Yz,s)=(None,t) ->reached root start dispatcher(YaY s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY|+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(Yeqq _ _ _ s t E). }
assert(Enter:QJ.entry_call s(strlit "op_dispatch")[Yar]dispatcher(FEMPTY|+ (strlit "op",ValWord op))One).
{ exists[ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End QgM.
Module Qb4f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QxA QQ QG QN QT QJ.
Import Parameters.
Import QQC QKH Qfd QrL Qb4e Qcp Qa2 QqN QgM QZ Qao Qaa Qac Qab Qak ProtectedGlobal QaG QaF FrameIterationWork Qbd Qau Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Definition Yeqr {F}(initial:state 64 F)lo:=forall en t rv,reached QG.entry_call initial Ysu en ->evaluate(Ysu,en)=(Some(panSem.Return rv),t) ->forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)Ysu) (YSe++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeqs {F}(initial s t:state 64 F)ev rec lo:mapped initial ->reached QG.entry_call initial Yz s ->Yeqr initial lo ->lo<=scratchStart ->eval s Yar=Some(ValWord(n2w 74)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye1D s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(Yix _ initial s t(n2w 74)(proj1 Ms)Site Fetch Call)as At.
set(P:=fun x=>Ye1B s x ev rec lo).
intros z r Run Good.
refine(Yd8S QG.entry_call initial P(fun x y D _ _=>Ye1C s x y ev rec lo D)blob_effect _ M 3(n2w 74) (YaY s(n2w 74))z r Yeqn eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args Check Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(YEu QG.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ysu,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached QG.entry_call initial Ysu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yeqo en u ex(proj1 Mx)Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(YSe++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _)blob_catalog_keys k I)as Checked.
exact(YbP k _(YbL k 10)_ Checked en u _(proj1 Mx)Body). }
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;apply W;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B&H&Cap&Rest).
split.
+split;[unfold YE in*;rewrite Key by(cbn;tauto);exact Ex|split;[rewrite Key by(cbn;tauto);exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Key by(cbn;tauto);exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Key by(cbn;tauto);auto.
+split;[intros k I;rewrite Key by(apply in_or_app;auto);exact(Kx k I)|].
intros a A Bnd;exact(eq_trans(W a A)(Wx a A Bnd)).
Qed.
End Qb4f.
Module Qb4g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF Q6K QaF FrameIterationWork Qao QQ QrL Qae Qbs Qab.
Open Scope N_scope.
Theorem Yeqt {F}(a out:state 64 F)hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped a ->Yn a hp ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a -> (forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(Yhp a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_&_&Limit);pose proof(Before x W);apply Words;lia.
Qed.
Theorem Yequ {F}(a out:state 64 F)hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped a ->Yn a hp ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(Yz,a)=(None,out) -> (forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply Yeqt;eassumption.
Qed.
End Qb4g.
Module RegisteredStackPhrase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb9 QcF Q6K QaF FrameIterationWork Qao QQ Qcp QrL Q9M Q9N QQC QwR Q9Y Qad Qae Qbs QY Qaq QaC QZ Qab.
Import Qb4d Qb4f QG QJ Qac QaQ QjV QaL QbW.
Open Scope N_scope.
Import Qb4g QKH Qfd QfK QeR Qaa Qbm Qaj.
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yeqv(s:state 64 F):=reg s/\ Ya6 s ev rec/\ forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:Yl t=Yl s ->Yeqv s ->Yeqv t.
Proof.
intros Frame(R&St&W);split;[exact(Ygs s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(YiC s t ev rec);[exact(f_equal(@Yx F)Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem Yeqw stmt s t o fuel:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yeqv s ->evaluate(stmt,s)=(o,t) ->YaZ o ->Yeqv t.
Proof.
intros Check M Fr Owned Room Before(R&St&W)Run Flow.
destruct(Yt1 stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1&Keys&Low).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Yeqt s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Ptr Owned Room Before Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (fun p B=>Low p(N.le_trans _ _ _ B Max))R)as(R1&W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.
Module Qb4h.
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
Import Qa7 Qau QT Qhi Qab QaT QJ Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Open Scope N_scope.
Import Qxr.
  Definition YS2(lo:N)(prior:list table_instance):=forall p,Ygm prior p ->lo<=w2n p.
Lemma Yeqx lo:YS2 lo[].
Proof. intros p(src&I&_);destruct I. Qed.
Lemma Yeqy lo prior fresh:YS2 lo prior ->lo<=w2n(Yq fresh) ->YS2 lo(fresh::prior).
Proof.
intros Fl Lo p(src&I&A&B);destruct I as[<-|I];[rewrite<-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.
  End Qb4h.
Module Qy9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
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
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ QaL Qiq QaE Qbb QbJ QjZ Qkz QeN QCA Qaa Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QPQ QaL QQT QQw.
Import QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr Qxr QaT QTc QDz QOV Quw QTn QFJ QIl QGE QjZ QCy QRp Qm4 Qaz8 QTo QSp QRS QMA QjI Qar Qaa Qbs.
Local Opaque Yi guestAst evaluate.
  Import QAx Qb4h.
  Definition Yr8 {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbN/\ YQj x tx floor log kbuf address prior(w2n rn) /\ Ytr x log(w2n rn)(YwZ x tx address prior) /\ Yam x bs pl rows n bo arr tx log builder msg fence first/\YuG x tx log/\ YuZ x bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,Ygm prior p ->exists q,List.In q L/\Yq q=p).
Lemma YVQ {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yr8 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn&L&R);exists rn,prior,L;exact R. Qed.
Lemma Yeqz {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,Yr8 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn&prior&L&R);exists prior,rn,L;exact R. Qed.
  Definition Yj7 {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior,Yr8 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\YS2 lo prior.
Lemma Yer0 {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior&R&_);exact(YVQ x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.
Lemma YJ6 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yl y=Yl x ->Yr8 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->Yr8 y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn&L&N&Cap&D&T&R&O&E&Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YeKF x y _ _ _ _ _ _ _ Fr D).
- change(Ytr(Yl y)log(w2n rn)(YwZ(Yl y)tx address prior));rewrite Fr;exact T.
- exact(YeWk x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(YeX3 x y _ _ Fr O).
- exact(YeX4 x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.
Theorem Yer1 {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yr8 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yr8 y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn&L&N&Cap&D&T&R&O&E&Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Yde x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(YeXb x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry&Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(YeXc x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Yde x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeIr x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;apply Keep;unfold YA in Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- lia.
-- pose proof(Yjf x hp outer b n0 Tro Seg);lia.
-- pose proof(Yjf x hp r b n0(proj1(Rws r Ir))Seg);lia.
+intros i I C0 C16.
rewrite(YeXj x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(YeXj x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(YeXj x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+exact(YeXk x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(YeXk x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(YeXj x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeXj x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeXj x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yj in*;rewrite Keep;[exact Gc|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
Lemma YWL {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yl y=Yl x ->Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yj7 y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior&R&Fl);exists prior;exact(conj(YJ6 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End Qy9.
Module QyY.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF FrameIterationWork Qao Qbs Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QAx QaE Qat.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:= (fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End RollbackDispatch.
End QyY.
Module Qb4i.
Import QaU Qbd Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF QaF FrameIterationWork Qao QQ Qcp QrL Qae Qbs QaC QZ Qab.
Import QJ QaL.
Open Scope N_scope.
Import Qaa.
Import RegisteredStackPhrase Qap QaA QfX QaF.
Import Qag.
Import Ast.
Import QN QT Qhj.
Local Opaque evaluate Yi dispatcher guestAst.
Import Q7W QaE Qm4 Qat Qds.
Import asm.
Import panLang.
Import Qj6 Qke.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qbd QaP Qao.
Import Qaa QZ Qer QaI QaF FrameIterationWork QJ Qab QaC.
Import Qbs QQ Qag ProtectedGlobal Qae Qds QfX.
Import Qhj Qap QaA QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QvH QoA QDr Qao Qn5 QLG QN QaE Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qau QaC QaL Qag QQ.
Import QPH Qiq QSz QaP QaT QDz QjZ QCy QRp Qm4 QTn QUM QIl QGE QFJ Qxr QdQ Qar QwT Qaa Qbs Qy9 QyY Q7W.
Theorem Yer2 {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj7 y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&R&Fl)Hf Kj Kl Kc Bf Af;exists prior;exact(conj(Yer1 x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.
Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P:= (fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yer3(s t:state 64 F)stmt r:P s ->evaluate(stmt,s)=(r,t) -> (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yer2 s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live); [|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Yer4(s t:state 64 F)(op:word 64)ev rec:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->P z/\Ya6 z ev rec) ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&_).
exact(YWL z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
apply(YWL u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(Yer3 entry u Ynl _(YWL z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ynl,entry)(proj1 Mz)_ _ _ Body);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End FlooredDispatch.
Theorem Yer5 {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbN ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQj e tx floor log kbuf address prior(w2n rn) ->Ytr e log(w2n rn)(YwZ e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yam e bs pl rows n bo arr tx log builder msg fence first ->YuG e tx log ->YuZ e bs pl rows n bo arr tx log builder msg fence first L -> (forall p,Ygm prior p ->exists q,List.In q L/\Yq q=p) ->witer Qm4.journal_guard journal_body e w ->Yr8 w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(Yeb5 e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After(conj Re(conj OH(YeXY e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,(List.filter(fun r=>bool_decide(Yav r=32))rws).
assert(Cc:w2n count<=YbN)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(YyS log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yj w(YhA log i)off=Yj e(YhA log i)off).
{ intros off O;unfold Yj;apply Keep;right;unfold YA;rewrite Yo by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yj in*;rewrite Keep;[exact Gc|left;unfold YA;rewrite Yo by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
  Theorem Yer6 {F}(mid ep:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped mid ->Yj7 mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(epilogue_call,mid)=(None,ep) ->Yj7 ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(YeXo mid ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- exact(YWL mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(YWL w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior&Rm&Fl);exists prior;split;[|exact Fl].
destruct(YJ6 mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yer5 e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Qb4i.
Module Qb4j.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qa7 QlK Qdr Qts QpV QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Import Q7V QaL Qbi Qa7.
Lemma Yer7 {F}(s t:state 64 F)hp top tab segments records zones r q:YcV s hp tab segments records zones ->YuP segments records zones r ->Ybj t top q ->Yq q=Yq r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YuP(YwV segments hp top)records zones q.
Proof.
intros Dir Sep(Base&W&Wide&Live)Addr Origin.
pose proof Dir as(P&Name&Floor&Bounds&I& [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->YwV segments hp top b n)by(intros b n S;unfold YwV;destruct(decide _);[left|];exact S).
assert(Old:forall p n,YV r p n ->YxC(YwV segments hp top)p n/\Ye9Q records zones p n).
{ intros p n R;destruct(Sep p n R)as((b&len&S&L&H) &A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(YcF _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
assert(Header:b=Yq q/\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
destruct Lay as((F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _(or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold YwV;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+intros ad A;destruct(Rows ad A)as(b' &n&S&L&U);specialize(Bounds b' n S);left;lia.
+intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qb4j.
Module Qb4k.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qa7 Qar Qks Qeh QlK Qdr Qie QDN Qag QQ QT QJ QU Qae Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Import Q7V QaL Qct QEf Qb4j Qb3L QcI.
Theorem Yer8 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (forall x,YcJ key(Yav dst)x ->exists b n,YnK owns rows b n/\YA b n x) ->w2n key+Yav dst<=dimword 64 ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcV s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaR s hp dst ->Ydc s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuP segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YwV segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcV t top directory more records zones/\YpS hp segments records zones more records zones/\ YaR t top(YdN dst arrays) /\Ydc t top owns(YdN dst arrays::rows) /\ (forall r,List.In r(YdN dst arrays::rows) ->YuP more records zones r) /\ (forall b len a,YeE s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\ (forall b len a,YnK owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeE s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydc s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCL s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YnP s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,YcJ key(Yav dst)x ->exists b n,YnK protected rows b n/\YA b n x).
{ intros x X;destruct(Query x X)as(b&n& [O|Peer] &W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(Yelz s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=YwV segments hp top).
assert(Shape:more=segments \/(more=Yqg segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,YwV;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yp0 s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(Yer7 s t hp top directory segments records zones dst(YdN dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4k.
Module Qb4l.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qau QaL Qoq Qa7 Qbi Qar Qae QJ Qad Qab QQ QT QU QaP.
Open Scope N_scope.
Import QJe QcI QtC QrW QOT QL1 QqV Qon.
Import finite_map.
Import panLang.
Import Qau Qa7 Qar Qks Qeh QlK Qdr Qie QDN Qag QQ QT QJ QU Qae Qad Q7V QaL QEf Qb4j QcI Qb4k.
  Theorem Yer9 {F}(s t:state 64 F)hp owns r rows key value ret:YaR s hp r ->Ydc s hp owns(r::rows) ->(forall q,List.In q rows ->Yq r<>Yq q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->YpJ(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc9(table_arrays_at r))(table_stride r)key(Yav r) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (YdN r new=r \/w2n hp<=w2n(array_keys new)) /\YaR t stop(YdN r new) /\Ydc t stop owns(YdN r new::rows) /\ forall b n a,YnK owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yau(YnK owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YnK owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcF _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,YnK owns rows b n ->YA b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Yk7 s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End(proj1(YfH _ _)Full b n O)C). }
destruct(YpM s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (YdN r a=r \/w2n hp<=w2n(array_keys a)) /\ YaR t stop(YdN r a) /\Yau(YnK owns rows)(YdN r a)).
{ destruct(YeIE s t hp r key value ret Row H Ah Hi Q M T K V Run)as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(YrJ _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeWi t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=YdN r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yl6 s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YCG;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
Local Abbreviation body:=(Yh guestFn_htab_set).
  Theorem YerA {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YpJ(Yq dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst)) (Yc9(table_arrays_at dst))(table_stride dst)key(Yav dst) ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcV s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaR s hp dst ->Ydc s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuP segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YwV segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (YdN dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YcV t top directory more records zones/\YpS hp segments records zones more records zones/\ YaR t top(YdN dst arrays) /\Ydc t top owns(YdN dst arrays::rows) /\ (forall r,List.In r(YdN dst arrays::rows) ->YuP more records zones r) /\ (forall b len a,YeE s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\ (forall b len a,YnK owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeE s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydc s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCL s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YnP s hp directory segments records zones Dir b len Piece)]. }
destruct(Yer9 s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=YwV segments hp top).
assert(Shape:more=segments \/(more=Yqg segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,YwV;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yp0 s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(Yer7 s t hp top directory segments records zones dst(YdN dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb4l.
Module Qb4m.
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
Import Qg0 Qau Qar Qae QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL Qcv.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcI QL3 Qb4l Qm4 QaE QwT QG2 QrK Qmk QoL Qab Qoq.
  Definition YerB {F}(x:state 64 F)log b len(extra:word 64->Prop):=exists hp items count,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals x)journal_key=Some(ValWord count) /\ Ydc x hp(fun c k=>(c=b/\k=len) \/ (c=log/\k=YP))items/\ List.NoDup(map Yq items) /\ (forall i tab,w2n i<w2n count ->Yj x(YhA log i)0=Word tab ->List.In tab(map Yq items)) /\ (forall t,extra t ->List.In t(map Yq items)).
Definition YerC {F}(x:state 64 F)log b len:=YerB x log b len(fun _=>False).
Lemma YerD {F}(x y:state 64 F)hp owns items:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->Ydc x hp owns items ->Ydc y hp owns items.
Proof.
intros Mem Dom Byte(Rows&Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 x y hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma YerE {F}(x y:state 64 F)log b len extra:Yl y=Yl x ->YerB x log b len extra ->YerB y log b len extra.
Proof.
intros Same(h&items&count&P&A&L&N&Gr&ND&C&Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold Yn;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _(conj ND _)))))).
- exact(YerD x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold Yj;rewrite Mem;exact C|exact Covered].
Qed.
Lemma YerF {F}(s t:state 64 F)hp owns items tab key rv r:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ydc s hp owns items ->List.NoDup(map Yq items) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->List.In tab(map Yq items) ->Yq r=tab ->YaR s hp r ->YZC hp r key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key -> (evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/ (exists value,Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->exists stop items',Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ Ydc t stop owns items' /\map Yq items'=map Yq items/\ (forall b n a,owns b n ->YA b n a ->memory t a=memory s a) /\ FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q&Eq&I).
assert(q=r)by(apply(Ya8 s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre&post& ->);rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
pose proof(Ywu s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(Yd35 s t hp owns pre r post Gr ND D B Writes(proj1(Yd46 s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G&W).
exists hp,(pre++r::post).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(YbP journal_key _(YbL journal_key 10)(Yh guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Del).
- assert(Ne:forall q,List.In q(pre++post) ->Yq r<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq pre)(map Yq post)(Yq r)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YBZ s hp owns _(r::pre++post) (fun a=>proj2(middle_members pre post r a))Gr)as Group.
destruct(Yer9 s t hp owns r(pre++post)key v rv Row Group Ne Bounds(YeIw hp r key J)H Al Lim M T K V SetRun)as(top&arrays&P&At&Span&Origin&Ready&Members&Keep).
exists top,(pre++YdN r arrays::post).
refine(conj P(conj At(conj(proj2 Span)(conj _(conj _(conj _ _)))))).
+exact(YBZ t top owns _ _(fun a=>proj1(middle_members pre post(YdN r arrays)a))Members).
+rewrite !map_app;reflexivity.
+intros b n a O A;exact(Keep b n a(or_introl O)A).
+exact(YbP journal_key _(YbL journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)SetRun).
Qed.
Import Qaa.
Lemma YerG {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:YerB w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=YbN ->w2n(count-n2w 1)%w<w2n count ->Yj w(YhA log(count-n2w 1)%w)0=Word tab ->Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en ->Yn en hp ->Yq r=tab ->YaR en hp r ->YZC hp r key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YerB fin log b len extra/\forall a,YA b len a ->memory fin a=memory w a.
Proof.
intros(h&items&c&P&Al&Lim&N&Gr&ND&C&Covered)Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as<-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold Yn in E,H;rewrite H in E;injection E as<-.
assert(Ge:=YerD w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(YerF en fin hp _ items tab key rv r M H Al Lim Ge ND ltac:(intros base bytes[[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]]) (C _ _ Lt Tab)Addr Row J T K Run)as(top&items' &Ptr&A&Max&G&Eq&W&Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _(conj G(conj _ _)))))).
+rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+now rewrite Eq.
+split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B&U).
unfold Yj in*;rewrite(W log YP _(or_intror(conj eq_refl eq_refl)))in Slot.
*now rewrite Mem in Slot.
*unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.
Definition YJK {F}(x y:state 64 F)log:=forall b len extra,88<=w2n b ->24<=len ->(forall hp,Yn x hp ->w2n b+len<=w2n hp) ->YerB x log b len extra ->YerB y log b len extra/\forall a,YA b len a ->memory y a=memory x a.
Lemma pass_frame {F}(x y:state 64 F)log:Yl y=Yl x ->YJK x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(YerE x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.
Lemma YerH {F}(x y z:state 64 F)log:Yl z=Yl y ->YJK x y log ->YJK x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr&W).
split;[exact(YerE y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qb4m.
Module Qb4n.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF QaF FrameIterationWork Qao QQ Qbs Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase Qap QaA QfX QaF.
Import Ast.
Import QN QT Qhj.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qm4 Qat Qa2 Qer.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Definition YTH(op:word 64):bool:=match Yf6 op dispatcher with|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys|_=>false end.
Lemma YTN {F}(s t:state 64 F)op:mapped s ->eval s Yar=Some(ValWord op) ->YTH op=true ->evaluate(Yz,s)=(None,t) ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold YTH in Check;destruct(Yf6 op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(Yly _ _ _ R(YaY s op)eq_refl)as(_&Same&_);rewrite Same in Exec.
exact(YbP key _(YbL key 8)p(proj1(forallb_forall _ _)Check key In) (YaY s op)z r(proj1 M)Exec). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run).
- pose proof(YI _(YaY s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run)).
exact(YbP key _(YbL key 6)Ynl ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
Lemma YerI b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->YTH(n2w b)=true.
Proof.
intros[Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b[144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall(fun n=>YTH(n2w n))_)_ b In);vm_compute;reflexivity.
Qed.
End Qb4n.
Module Qb4o.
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
Import QN QT Qbb QfC Qae QaP QZh Qau Qa7 QJ Qab Qf1 QiQ QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha Qbh QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8 QlW QaX.
Import ProtectedGlobal.
Import QbJ QaN QaI Qfp Qom QrT QfA QaYA Qa0 Qbk Qfq QbW QbC Qmv QasP Qva Qke Qof Qc4 QbX QhC Q8U QtE Qa0a Q0y Qa0y Qhl QgU QcJ Qe3 QaR Qqm QaZt QiY QaY7 Qsu QO2 QPC Q8C Qcw QaoF Qat.
Import FrameIterationWork Qa5.
Import Qdr QlK QBq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YerJ {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp(YdC(Ybz bs pl rows n log bo arr region tx)tx)(old++fresh) ->exists r,FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq r)) /\Yav r=60/\w2n arr+128<=w2n(Yq r) /\ YaC s hp r/\Yau(YNZ bs tx(old++fresh))r/\Yau(fun b len=>b=buf/\len=64)r/\ YuP segments records zones r.
Lemma YerK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yl t=Yl s ->YerJ s bs pl rows n bo arr tx log builder buf segments records zones ->YerJ t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(YerJ(Yl t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qb4o.
Module Qb4p.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU Qag QbX Qab Qbh Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qck QauJ Qcy QbW.
Import Qb4o Qlr.
  Theorem YerL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->YerJ s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YerJ t bs pl rows n bo arr tx log builder buf next records zones/\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq r)) /\ FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) /\ YaC s hp r/\YaC t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&B&Y&ND&Gr&Bounds).
destruct(Index hp old fresh H B Y Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(extra:=fun b len=>YV r b len \/external b len).
assert(Extra:forall h,Yn s h ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P b len[Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold Yn in P;rewrite H in P;injection P as<-.
destruct Ready as(L&_&Wide&Content);exact(YhH s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])xs ->List.Forall2(YaU s tx)tx_rows ys ->Yd1 s h owns(xs++ys) ->forall item,List.In item(xs++ys) ->Yau extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(YqQ s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YU in*;tauto. }
assert(Orig:Ya2 s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaU s bs)(block_rows++[YaJ])xs ->List.Forall2(YaU s tx)tx_rows ys ->Yd1 s h owns(xs++ys) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(xs++ys) /\Yq q<>tab/\YV q b len) /\YA b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b&len&R&W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(Ye9M s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top&os&fs&P&Align&Hi&Bo&Tf&Full&Grow&Keep&_).
assert(SameName:FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true))by(exact(Yap _ _(proj1 storage_allocation_keeps_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:YaC t top r).
{ pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yn in P';rewrite P in P';injection P' as<-.
destruct(YqQ t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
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
End Qb4p.
Module Qb4q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau QbM Qa7 Qar Qae Qa0 Qde QaT Qbk Qck QJ Qab QT Qo9 QRY.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qarv ProtectedGlobal QOS QaP.
Import QauR QhH Qay Qbb Qju Qab Qaue Qb4o.
  Theorem YerM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya2 s bs pl rows n bo arr tx log builder ->YerJ s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)52 ->YerJ t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&Catalog).
pose proof(QhH.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Globals,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YA in Bound;lia.
- unfold YA in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YU,buf in*;unfold YA in Cell;lia. }
destruct(YeAt s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Ydn s hp r b len Ready Seg);unfold YA in Cell;right;lia.
Qed.
End Qb4q.
Module Qb4r.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU Qag QbX Qab Qbh Qau Qfq QbM Qa0 QdC Qa7 Qar.
Import alignment.
Import QcJ QbC QbA Qck Qde Qg5 QcQ.
Import alignment.
Import Qcy QbW Qb4o.
Example witness_preserves_storage_index:forallb(Qag.entry_ok(Yaf true)Yrs)(functions guestAst)=true/\keeps_key(Yaf true)Yrs after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
  Lemma YerN {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya2 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yaf true)=FLOOKUP(globals en)(Yaf true) ->YerJ en bs pl rows n bo arr tx log builder buf segments records zones ->YerJ last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaU last bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaU last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yd1 last next owns(old++fresh)).
{ apply(YxZ en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydn en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybz;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yn in P;rewrite H in P;injection P as<-.
destruct(YqQ last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf3 en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Ydn en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qb4r.
Module Qb4s.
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
Import QN QT QU QQ QaP Qad QhS Qeg Qae QJ Qba Qdl Qms QG Qhi Qgq QY QmZ Qjs Qj0 Qab Qh8 QlP Qnk QnZ Qn0 Qnl Qar QdZ QoE Qjj Q0a QZO Q5o Qmp Qc5 QaYA QaT QeE Qa0 Qca Qbk QaYC Qag Qfq QeV QOS Qau Qa7 QbW Qoq Qaub Qbb QfC Qac Qzv QauZ Qaua QatJ QaN QasP.
Import Qfj ProtectedGlobal.
Import Qao Qa6 Qf1 Qva Qke Qof Qc4 QbX QlW QqB QuH QhC Q8U QtE Qa0a Q0y Qa0y QT7 QaX Qyw QaBZ QbJ Qez Qhl QjD QcQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
  Import Qlr.
Definition YerO {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=exists hp ix,Yn s hp/\aligned 3 hp/\w2n h0<=w2n hp<=w2n Yy/\ FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) /\Yav ix=60/\YaC s hp ix/\Yau(Yu5 owns buf)ix/\Yq ix=Yq ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma YerP {F} ref h0 buf owns(s t:state 64 F):Yl t=Yl s ->YerO ref h0 buf owns s ->YerO ref h0 buf owns t.
Proof.
intros E(hp&ix&H&A&Rg&G&W&R&Sep&Addr&Orig).
exists hp,ix;split;[change(Yn(Yl t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(Yl t))(Yaf true)=Some(ValWord(Yq ix)));now rewrite E|split;[exact W|split;[change(YaC(Yl t)hp ix);now rewrite E|auto]]].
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
Lemma YerQ:forall s t rv,reached root start(YhT true)s ->Ya s(strlit "kb")buf ->YerO ref h0 buf owns s ->evaluate(YhT true,s)=(Some(panSem.Return rv),t) ->YerO ref h0 buf owns t/\Ycd owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp&r&H&A& (Lo&Max) &Name&Width&Ready&Apart&Addr&Prior).
destruct(YeB6 true s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye03 true s en C Site)as(tab&key&val&Table&T&Kk&V).
rewrite(proj2(Yaj _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as<-.
pose proof(YeBA true s en buf C K Site)as Arg.
destruct(YpF YbjL(YhT true)s en setter(w2n hp)setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YeLb initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaC en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbJ _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YhH s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(Ye7T true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site a);unfold YA in Cell;unfold YU in Ap2;lia. }
assert(Bounds:forall b len,Yu5 owns buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YeBB en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart Bounds BufAl ltac:(pose proof(w2n_lt h0);lia)T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away2&Rel&Words).
assert(Glob:FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true)).
{ exact(Yap _ _(proj1 storage_allocation_keeps_index)(YhT true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(YdN r arrays);split;[change(Yn(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(YaC(Yl t)top(YdN r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(Ye7T true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site x);unfold YA in Cell;unfold YU in Ap2;lia.
Qed.
End Alloc.
End Qb4s.
Module Qb4t.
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
Import QN QT QaP Qad QhS Qeg QJ Qms Qhi Qgq QdG Qem Qjs Qj0 Qab Qnm Qh8 QlP Qnk QnZ Qn0 Qnl Qar QdZ QaK QoE Qjj Q0a QZO Q5o Qmp Qc5 QaYA QaT QeE Qa0 Qca Qbk QaYC Qfq QeV QOS Qau Qa7 QbW Qoq Qbb QfC QaZ QauZ Qaua QatJ QaN QasP.
Import Qfj ProtectedGlobal.
Import Qao Qa6 Qf1 Qva Qke Qof Qc4 QbX QlW QqB QhC Q8U QtE Qa0a Q0y Qa0y QT7 QaX Qyw QaBZ QbJ Qez Qhl QjD QcQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qlr Qb4s Qa7 QdG.
  Definition YerR(ai si:table_instance):=Yau(YV ai)si/\Yau(YV si)ai.
Lemma YerS {F}(s:state 64 F)hp r:YaC s hp r ->forall c k,YV r c k ->w2n c+k<=w2n hp.
Proof. intros(B&_&Wide&C)c k S;destruct(YhH s hp _ _ _ _ C B Wide c k S)as(_&_&Hi);exact Hi. Qed.
  Lemma YerT {F}(s:state 64 F)hp r:YaC s hp r ->forall c k,YV r c k -> (c=Yq r/\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_&_&_&C);destruct C as(_&_&_&_&_&Shape).
assert(Lay:exists pos cap',YdT s(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))pos(Yav r)(table_stride r)cap' /\cap'=Yc9(table_arrays_at r)).
{ destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos&cap' & ((Hd&NE&OE) &K88&KN&_) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.
  Import Qc5 Qem QaK.
Lemma YerU {F}(s:state 64 F)tab off v v':Yao s tab off v ->Yao s tab off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma YerV(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.
  Lemma YerW {F}(s:state 64 F)stop tab size stride segs hp r:YAD s stop tab size stride segs ->YaC s hp r ->Yq r=tab ->forall c k,YV r c k ->w2n tab<=w2n c/\w2n c+k<=w2n stop.
Proof.
intros(ks&ns&ord&half&L&Hd&_&_&_&_&_&End&_)(B&W&Wide&C)Addr.
destruct C as(_&_&_&_&EndR&Shape).
assert(LH:exists pos next,YdT s(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))pos(Yav r)(table_stride r)(Yc9(table_arrays_at r)) /\ Ydt s(Yq r)(n2w 0)next(Yc9(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay&Hr&_)|(pos&next& ((Lay&Hr) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos&next&Lr&Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88&NO&OL) &K88&KN&_&_&_&S8&S32&S40&_&S48).
pose proof Lr as((H88' &NO' &OL') &K88' &KN' &_&_&_&S8' &S32' &S40' &_&S48').
pose proof(YerU s tab 32 _ _ S32 S32')as Ek.
pose proof(YerU s tab 40 _ _ S40 S40')as En.
pose proof(YerU s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_&C80).
destruct(Hr 80(n2w(Yc9(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_&C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt Yy);pose proof(w2n_lt stop).
assert(Ec:2*half=Yc9(table_arrays_at r)).
{ change((2*half)mod dimword 64=Yc9(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(YerU s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply YerV;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.
Import Qfq QbW.
Example YerX:Yaf false=strlit "bal_idx_accts" /\Yaf true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YerY {F}(s:state 64 F)lo buf ai si ha hs:initialized_builder_tables s lo buf builder_rows ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ai)) ->YaC s ha ai ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq si)) ->YaC s hs si ->YerR ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct YerX as(Na&Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1&_&_&_&stop2&G2&_&E2&stop3&G3&_&E3&_).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(YerW s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(YerW s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_&HiA);destruct(SpS c k Sc)as(LoS&_);unfold YU;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS&_);destruct(SpA c k Sc)as(_&HiA);unfold YU;lia.
Qed.
End Qb4t.
Module Qb4u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat QDk Qau Qa7 Qa0 Qde QaT Qbk QJ Qab QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qarv QOS Qeg QaP QbW.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QW9 QatH QatJ Qoq QatK QauZ Qaua QeV Qke Qjs Qauc QauR Qdr QDN QT0 Qju Qlr Qb4t Qfq QbW.
  Definition builder_indices_apart {F}(s:state 64 F):=forall ai si ha hs,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ai)) ->YaC s ha ai ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq si)) ->YaC s hs si ->YerR ai si.
Lemma YerZ {F}(s:state 64 F)lo buf:initialized_builder_tables s lo buf builder_rows ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(YerY s lo buf ai si ha hs Init). Qed.
      End Qb4u.
Module Qb4v.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qe2 Qbk Qca QeE QaT Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdp QgU QbX Qab Qay Qbh Qau Qfq QeV QbM Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez Qck Qde Qcy QatK QbW.
Import Qju.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat QDk Qau QbM Qa7 Qar Qae QcJ QbC Qa0 Qbh Qde QaT Qbk Qck QZ QQ QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qarv ProtectedGlobal QOS QaP.
Import QauR QbW Qju Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau QbM Qa7 Qar Qae QcJ QbC Qa0 Qbh Qde QaT Qbk Qck QZ QQ QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Import alignment.
Import Qarv ProtectedGlobal QOS QaP.
Import QauR QbW Qay Qbb Qju Qab.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qe2 Qbk Qca QeE QaT Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdp QgU QbX Qab Qay Qbh Qau Qfq QeV QbM Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez Qck Qde Qay.
Import alignment.
Import Qdr Qcy Qju QWW Qauf.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qe2 Qbk Qca QeE QaT Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdp QgU QbX Qab Qay Qbh Qau Qfq QeV QbM Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez Qck Qde QcQ.
Import alignment.
Import QbW Qmv.
Import Qb4o Qju Qaue Qauf QvU Qb4p Qb4q Qb4r.
Import Qb4u QayF Qcv Qcy QbM QWW Qbb.
  Definition Yera {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=Yrm s bs pl rows n bo arr tx log builder buf segments records zones/\ YerJ s bs pl rows n bo arr tx log builder buf segments records zones/\ builder_indices_apart s.
  Lemma Yerb {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Ya2 s bs pl rows n bo arr tx log builder ->Yera s bs pl rows n bo arr tx log builder buf segments records zones ->exists hp ai si,Yn s hp/\ FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ai)) /\YaC s hp ai/\ FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq si)) /\YaC s hp si/\ (forall b len,YV ai b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\ (forall b len,YV si b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\ Yau(fun b len=>b=buf/\len=64)ai/\Yau(fun b len=>b=buf/\len=64)si/\ w2n arr+128<=w2n(Yq ai) /\w2n arr+128<=w2n(Yq si).
Proof.
intros(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds)(Ia&Is&_).
destruct(Ia hp old fresh H B T Gr)as(ai&Na&Wa&Oa&Ra&Pa&Ka&_).
destruct(Is hp old fresh H B T Gr)as(si&Ns&Ws&Os&Rs&Ps&Ks&_).
assert(Span:forall r,YaC s hp r ->Yau(YNZ bs tx(old++fresh))r ->forall b len,YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(Ydn s hp r b len R Seg)as(L&E).
pose proof R as(Lo&_).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold YU in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.
  Lemma Yerc {F}(s t:state 64 F)ai si ha hs ha' hs':builder_indices_apart s ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ai)) ->YaC s ha ai ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq si)) ->YaC s hs si ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) ->YaC t ha' ai ->YaC t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:Yq ai'=Yq ai)by congruence.
assert(Es:Yq si'=Yq si)by congruence.
rewrite(Ya8 t ha2 ha' ai' ai(YaQ _ _ _ Ra2)(YaQ _ _ _ Ra')Ea).
rewrite(Ya8 t hs2 hs' si' si(YaQ _ _ _ Rs2)(YaQ _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
Lemma Yerd {F}(s t:state 64 F):Yl t=Yl s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(Yl t))(Yaf false)=Some(ValWord(Yq ai)))in Ga.
change(FLOOKUP(globals(Yl t))(Yaf true)=Some(ValWord(Yq si)))in Gs.
change(YaC(Yl t)ha ai)in Ra;change(YaC(Yl t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
  Lemma Yere {F}(s t:state 64 F)hp r:YaC s hp r ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->YaC t hp r.
Proof. intros R D B K;exact(YeLh s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma Yerf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yl t=Yl s ->Yera s bs pl rows n bo arr tx log builder buf segments records zones ->Yera t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia&Is&Ap);split;[exact(YeBI s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(YerK s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(Yerd s t E Ap)].
Qed.
Theorem Yerg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya2 s bs pl rows n bo arr tx log builder ->Yera s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)52 ->Yera t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia&Is&Ap)Globals D Byte Around.
split;[exact(YeBH s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(YerM s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(Yerb s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))as(hp&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_&_&Oa&Os).
assert(K:forall r,w2n arr+128<=w2n(Yq r) ->YaC s hp r ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(Ydn s hp r b len R Seg);unfold YA in Cell;right;unfold buf0 in*;lia. }
exact(Yerc s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals)ltac:(now rewrite Globals) (Yere s t hp ai Ra D Byte(K ai Oa Ra))(Yere s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma Yerh {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya2 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yaf false)=FLOOKUP(globals en)(Yaf false) ->FLOOKUP(globals last)(Yaf true)=FLOOKUP(globals en)(Yaf true) ->Yera en bs pl rows n bo arr tx log builder buf segments records zones ->Yera last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia&Is&Ap).
split;[exact(YeCc en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(YerN en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(Yerb en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))as(h&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_).
unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
assert(K:forall r,(forall b len,YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) ->forall b len a,YV r b len ->YA b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold YA in Cell;lia. }
exact(Yerc en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks(Yere en last hp ai Ra D B(K ai Sa))(Yere en last hp si Rs D B(K si Ss))).
Qed.
Theorem Yeri {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->Yera s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yera t bs pl rows n bo arr tx log builder buf next records zones/\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq r)) /\ FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) /\ YaC s hp r/\YaC t top r) /\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq r)) /\ FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) /\ YaC s hp r/\YaC t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia&Is&Ap)Ext Run.
destruct(YeBK s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)as(A& (h1&t1&ai&H1&T1&Ga&Ka&Ra&Ra')).
destruct(YerL s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)as(S& (h2&t2&si&H2&T2&Gs&Ks&Rs&Rs')).
split;[split;[exact A|split;[exact S|exact(Yerc s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem Yerj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->Yera s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yera t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@Yeri F);try eassumption.
Qed.
Theorem Yerk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) ->Yera s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yera t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(Yerj s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W].
Qed.
End Qb4v.
Module Qb4w.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import QkZ Qeh Qdr Qau Qar Qa7 QbW Qcv Qcy.
Open Scope N_scope.
Import Qok.
  Definition Yerl {F}(s:state 64 F)hp directory segments records zones ceiling:=Y63 s hp directory segments records zones ceiling/\ (forall item,FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq item)) ->YaC s hp item ->forall b len,YV item b len ->w2n b+len<=ceiling).
Lemma Yerm {F}(s:state 64 F)hp directory segments records zones ceiling:YcV s hp directory segments records zones ->w2n hp<=ceiling ->Yerl s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(YeD2 s hp directory segments records zones ceiling Dir Bound)|].
intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(YhH _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.
Lemma Yern {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:YcV s hp directory segments records zones ->Yerl s hp directory segments records zones ceiling -> (forall b len,YeE s hp directory segments records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq index)) ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->YaC s hp index ->YaC t top index ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq sindex)) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) ->YaC s hp sindex ->YaC t top sindex ->Yerl t top directory more records zones ceiling.
Proof.
intros Dir(Reads&SReads)Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(YeD3 s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:Yq item=Yq sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(Ya8 t top top item sindex(YaQ t top item Ready)(YaQ t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qb4w.
Module Qb4x.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qay Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez QbA Qck QhH Qay.
Import alignment.
Import Qdr Qb4v.
  Theorem Yero {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->Yera s bs pl rows n bo arr tx log builder keybuf segments records zones -> (forall b len,segments b len ->next b len) ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Yera t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp&old&fresh&_&_&_&BsFit&TxFit&Bs&Ts&Block&Tx&_&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcJ addr(record_key_size row)a ->exists b len,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len/\YA b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Yera en bs pl rows n bo arr tx log builder keybuf segments records zones)by(exact(Yerf s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(Yerf fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(Yerk en fin bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv keybuf segments next records zones Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
End Qb4x.
