From Candidate Require Import ProofBatch0067 ProofBatch0054 ProofBatch0047 ProofBatch0051 ProofBatch0040 ProofBatch0012 ProofBatch0011 ProofBatch0002 ProofBatch0044 ProofBatch0006 ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0024 ProofBatch0003 ProofBatch0023 ProofBatch0045 ProofBatch0046 ProofBatch0055 ProofBatch0068 ProofBatch0039 ProofBatch0028 ProofBatch0038 ProofBatch0034 ProofBatch0025 ProofBatch0052 ProofBatch0041 ProofBatch0053 ProofBatch0049 ProofBatch0069 ProofBatch0090 ProofBatch0065 ProofBatch0074 ProofBatch0062 ProofBatch0056 ProofBatch0058 ProofBatch0057 ProofBatch0037 ProofBatch0071 ProofBatch0021 ProofBatch0001 ProofBatch0070 ProofBatch0010 ProofBatch0042 ProofBatch0029 ProofBatch0026 ProofBatch0032 ProofBatch0060 ProofBatch0036 ProofBatch0035 ProofBatch0020 ProofBatch0043 ProofBatch0061 ProofBatch0059 ProofBatch0004 ProofBatch0073 ProofBatch0022 ProofBatch0014 ProofBatch0050 ProofBatch0075 ProofBatch0018 ProofBatch0008 ProofBatch0063 ProofBatch0077 ProofBatch0066 ProofBatch0083 ProofBatch0084 ProofBatch0082 ProofBatch0081 ProofBatch0005 ProofBatch0033 ProofBatch0064 ProofBatch0009 ProofBatch0030 ProofBatch0072 ProofBatch0089 ProofBatch0086 ProofBatch0087 ProofBatch0076 ProofBatch0078 ProofBatch0080 ProofBatch0031 ProofBatch0017 ProofBatch0019 ProofBatch0088.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith Relations.Relation_Operators Relations.

Module QbOw.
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
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import Parameters.
Import QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qah Qdy QfQ Qao Qcv Qcq Qcs Qav QG QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag QbO QEt QGN Qaty Qcj Qkk QbR QUr Qar QauS Qh5 QauU Qem Qaud QauA Qe9 Qhv Qdf QkI Qauc QauG QauM QauR Q0Y QatC QatD QJc QS1 QbOt Qm1 QbOu QbOm QjS QbOv QVK Qd7 QnQ.
Theorem Yg3N {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones floor f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YcM u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->
Ylr u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywh u bs pl rows n bo arr tx log builder key 20) ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->Yv1 directory records zones floor ->
YiN start u ->YiN start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(Yeam u hp directory segments records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia) (proj2 Range))as(Directory&Prefix).
refine(Yg3M start en b u z bs pl rows n bo arr tx log builder hp directory(Yeak segments prefix len)records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old&fresh&Bl&Tx&Group&Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p&n0&Part&Lo&Hi) &Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End QbOw.

Module QbOx.
Import Qar.
Import Base.
Import words.
Import panSem.
Import Qbb Qas QaQ QaH QY Qbt.

Lemma Yg3O {F}(s:state 64 F)bs specs items:
List.Forall2(YaR s bs)specs items ->List.NoDup(map Yx items) ->
forall x y,List.In x specs ->List.In y specs ->x<>y ->
exists r q,List.In r items/\List.In q items/\YaR s bs x r/\YaR s bs y q/\Yx r<>Yx q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(Qbt.Ybl s bs more rest y Rows Y)as(pre&q&post&Eq&By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(Qbt.Ybl s bs more rest x Rows X)as(pre&r&post&Eq&Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite<-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r&q&Ir&Iq&Bx&By&Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.

Import Qbd Qad QaI Qaq.
Open Scope N_scope.




Import QarV.



Import QaA Qbs Qcl QbG.
End QbOx.

Module QbOy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qang QjS QbOV Qana QaQ QbOW Qbb Qbd QbQ Qb1 Qad.
Import alignment.
Import QN QT QbOX QSK QuD Qacy QQ QgD QZ QU Qaq Qah Qm1 Qfg Qa5 QfB.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QaW Qbs Qcl QfZ Qbt Qb9 QfL QiM QbA Qbb QbOx.
Lemma Yg3P {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:
List.Forall2(YaR s bs)specs items ->List.NoDup(map Yx items) ->
YdP s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->
Yj s bs(record_offset row)=Word(Yx item) ->
Yan s bs(record_offset spec)(Yx peer) ->Ybe s hp peer ->
List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot(_&Bind)Ready.
destruct(Yg3O s bs specs items Rows ND row spec Ir Is Ne)as(x&y&Ix&Iy& ((_&X) &_) & ((_&Y) &_) &Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(Y3Y s hp owns items Group)as(G&_).
assert(E:peer=y)by(apply(Ya7 s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End QbOy.

Module QbOz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qang QjS QbOV Qana QaQ QbOW Qbb Qbd QbQ Qb1 Qad.
Import alignment.
Import QN QT QbOX QSK QuD Qacy QQ QgD QZ QU Qaq Qah Qm1 Qfg Qa5 QfB.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QaW Qbs Qcl QfZ Qbt Qb9 QfL QiM QbA Qbb QAz QbOy QG Qaf QJ Qaa Qab.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem Yg3Q {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
mapped start ->reached QG.entry_call start union_body s ->
YaZ s bs pl rows n bo arr tx log builder ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
record_offset br<>32 ->record_offset br<>72 ->Yj s bs(record_offset br)=Word dst ->
Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YiN start s ->YiN start t.
Proof.
intros owns M At(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)
Bin Tin Sizes NotSt NotIx D S Dst Src Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:YdP s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map Yx old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(Ybl s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybl s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ye6D start s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer
ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[YaF]) ->br<>spec ->Yan s bs(record_offset spec)(Yx peer) ->Ybe s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(Yg3P s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence)Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers YaF);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg2t start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yap _ _(proj1 decoder_keeps_ws) (union_body,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init) (union_body,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold Ybq;right;right;right;right;right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End QbOz.

Module QbP0.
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
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QC9 QUi QWw QLL QVl QbOz Qang QjS.
Theorem Yg3R {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:
mapped initial ->reached QG.entry_call initial(YMU off)s ->
List.In off[24;8;40;16;48] ->YaZ s bs pl rows n bo arr tx log builder ->
evaluate(YMU off,s)=(None,t) ->YiN initial s ->YiN initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeIF off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybl s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybl s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPY s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)
B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yx target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
apply(Yth initial end_ t Exit).
apply(Yg3Q initial en end_ bs pl rows n bo arr tx log builder br tr(Yx target) (Yx source)val M
(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(Yth initial s en Entry Own).
Qed.
End QbP0.

Module QbP1.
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
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QC9 QUi QWw QLL QVl QaB Qjn Qbl.
Local Abbreviation body:= (Yh guestFn_merge_tx_into_block).
Import QbP0 Qang QjS.
Theorem Yg3S {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:
mapped initial ->reached QG.entry_call initial body s ->
YaZ s bs pl rows n bo arr tx log builder ->
96<=w2n bs ->Yan s tx 32 storage ->Yj s storage 24=Word(n2w 0) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->YiN initial s ->YiN initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).

do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaD p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s(YMU off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);
pose proof(Yg3R initial st mid bs pl rows n bo arr tx log builder off M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Own)as NextReplay;
destruct(YeIG initial st mid bs pl rows n bo arr tx log builder(n2w 88)storage off M
(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G ltac:(reflexivity)Prior Slot Count Run)as(New&NewSlot&NewCount&K);
clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:Ypz u)end.
{ exists tx,storage;destruct G as(h&old&fresh&_&_&_&_&_&_&T&_);exact(conj T(conj Slot Count)). }
exact(Yth initial _ t(Ye6K _ t rv Outer R)Own).
Qed.
End QbP1.

Module QbP2.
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

Import Qez QbOp QbOs QbOw QbP1 QjS Qang.
Theorem Yg3T input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Ybo en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
evaluate(Ybo,en)=(None,fin) ->
YaZ en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
Ywb en(w_ts w)pins ->
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)+80<=floor ->
YiN start en ->YiN start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y3P en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YP _ _ C _ _ B)as Cb.
destruct(YeCe b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).

pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybl en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yx item))by(change(Yan(Yl b)tx 16(Yx item));rewrite B0;exact Slot).
assert(Peer:YSB en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
destruct(Y8I en bo arr idx w W
(YNu input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
YiN start y/\YaZ y bs pl rows n bo arr tx log builder/\Ywb y tx pins/\
YSB y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact(Yth start en(Yl en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YFp YbN b Q YdC).
{ intros x out r It Body Good Init.
pose proof Init as(_&Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDG b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(YLm YdC x Q Cx(fun _=>false)account_scan_writer(YeCf _ x Q Cx _)ltac:(intros q X;discriminate X)YdC ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(InitialReplay&Gu&Pu&Present&Cell&Current).
unfold Yv7 in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)
as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&AlignU&LimitU&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:YiN start result/\exists top more rs zs,w2n h<=w2n top/\Yo4 h parts records zones more rs zs/\
YcM result top directory more rs zs/\Ylr result top bs pl rows n bo arr tx log builder more rs zs/\
YaZ result bs pl rows n bo arr tx log builder/\
YqD result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YER tx cell pins a ->memory result a=memory u a) /\YK0 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNu input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
split;[exact(Yg3J start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run(Yth start(Yl u)u eq_refl InitialReplay))|].
destruct(YeDs u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDT input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(YeDi u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
split;[exact(Yg3F input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor(Yth start(Yl u)u eq_refl InitialReplay))|].
destruct(YeFB input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge(N.le_0_l _)B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YPW map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)YsO).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[YsO List.In];tauto. }
assert(Query:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywh u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeFS start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBv x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya7 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
split.
*refine(Yg3N start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M(Yae _ _ _ D)ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia)ltac:(lia)HeapFloor(Yth start(Yl u)u eq_refl InitialReplay));lia.
*refine(YeEt start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay&top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact(Yth start result(Yl result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(Ye6U u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBi h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeFT h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YbkE YbN b Q outer_guard YdC Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM&Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypz mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
apply(Yth start z fin Last).
refine(Yg3S start tail z bs pl rows n bo arr tx log builder tab val M(Yn _ _ _ _ _ _ ToMerge E)
ltac:(change(YaZ(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)
ltac:(lia)ltac:(change(Yan(Yl tail)tx 32 tab);rewrite EqTail;exact Slot32)
ltac:(change(Yj(Yl tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero)TailRun _).
apply(Yth start(Yl mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
Qed.
End QbP2.

Module QbP3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qang QjS QbOV Qana QaQ QbOW Qbb Qbd QbQ Qb1 Qad.
Import alignment.
Import QN QT QbOX QSK QuD Qacy QQ QgD QZ QU Qaq Qah Qm1 Qfg Qa5 QfB.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QaW Qbs Qcl QfZ Qbt Qb9 QfL QiM QbA Qbb Qeb QbOa QaV QLA Qsm QbOb QbOd QiL QCU Qcw QbOe QaB Qaf QJ Qa1.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qau QbOf QbOS QbOg QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg3U input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry opt s ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
YaZ s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->YiN start s ->YiN start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Opt)as At.
apply(Yg34 start s t bs pl rows n bo arr tx log builder key rv(path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(Yg2h input ctxt s0 k entry _ before D Root(Yn _ _ _ _ _ _ Opt Visit))as(nib&Now&Initial).
exact(Yg36 input ctxt s0 k before last nib v D(Yn _ _ _ _ _ _ At Visit)Initial Now Prior Saved End Ready).
Qed.
End QbP3.

Module QbP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qae Qad QQ QU Qbf QBb QsS Qfo Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qxo QzF Qc5 QbL QaB QaS Qah Qqd QHj Q2Q Q1w Qfg Qdo Qvp QJ Qaf Qab Qm1 Qfd QagO QjS QanU Qang.
Theorem Yg3V {F} root(start owner s t:state 64 F)ret:
mapped s ->reached root start(Yh guestFn_get_account)s ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,rt)) ->
reached root start(Yh guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
YiN owner z) ->YiN owner t.
Proof.
intros Map Site Run Optional.
rewrite YvS in Site,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&At&Get&Next&Tail&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yth owner z b eq_refl Z)as B.
pose proof B as((hp&ws&lo&hi&bs&storage&Hp&Hi&_) &_).
destruct(YaD(If Yqn Ygf panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(Yth owner u t Exit).
destruct(Yqd _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(YQ _ _ _ _ Get Map).
destruct(YpB _(YsE(w2n hp))_(YbVj(w2n hp))Ygf eq_refl b u None Mb(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Ygf,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(Yap _ _(proj1 block_pointer_after_init) (Ygf,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(YcaS b u hp Mb Hp Hi Call);lia).
apply(YduU owner b u hp Hp D WS BS W B).
exact(Ydtv owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds)D Byte WS BS W(proj1 B)).
Qed.
End QbP4.

Module QbP5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qang QjS QbOV Qana QaQ QbOW Qbb Qbd QbQ Qb1 Qad.
Import alignment.
Import QN QT QbOX QSK QuD Qacy QQ QgD QZ QU Qaq Qah Qm1 Qfg Qa5 QfB.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QaW Qbs Qcl QfZ Qbt Qb9 QfL QiM QbA Qbb Qeb QbOa QaV QLA Qsm QbOb QbOd QiL QCU Qcw QbOe QaB Qaf QJ Qa1.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qau QbOf QbOS QbOg QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Import QbP3 QbP4.
Theorem Yg3W input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry(Yh guestFn_get_account)s ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
YaZ s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->YiN start s ->YiN start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Visit))as Ms.
apply(Yg3V withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Arg;rewrite Arg in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(Yg3U input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(Yth start s en eq_refl Own))end.
Qed.
End QbP5.

Module QbP6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qang QjS QbOV Qana QaQ QbOW Qbb Qbd QbQ Qb1 Qad.
Import alignment.
Import QN QT QbOX QSK QuD Qacy QQ QgD QZ QU Qaq Qah Qm1 Qfg Qa5 QfB.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QaW Qbs Qcl QfZ Qbt Qb9 QfL QiM QbA Qbb QaC QgO Qcr QbOg.
Theorem Yg3X {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:
YaZ s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->Yo s hp ->Yo t next ->w2n hp<=w2n next<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
Yxi s t hp log ->YiN start s ->YiN start t.
Proof.
intros(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)
Log Hp Next Span D Byte W B Journal((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&WsEnd&Ws&_&Bg&Fit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in Bg;injection Bg as<-. unfold Yo in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as<-;injection Old as<-;injection H as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaF]) ->
Yan s bs(record_offset spec)(Yx peer) ->Ybe s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybl s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y3Y s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya7 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaF index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,Yg2q row a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros row In a(b&len&Seg&Cell)Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_&Apart).
pose proof(Apart log YJ b len ltac:(left;right;right;right;left;right;auto)Seg)as Dis.
unfold YB in Cell;unfold YU in Dis;lia. }
apply(Yg2t start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a[Control|[S|I]].
- apply Journal;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(Yg35 s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(Yg35 s hp index a(proj1 Link)I))|exact(Away _ IxIn a I)].
Qed.
End QbP6.

Module QbP7.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab QAa Qaak Qay Qb1 Qauo QbP6 QbOa Qang QjS Qbt.
Theorem Yg3Y {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->YaZ s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")(w_wr w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YiN start s ->YiN start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYa(Yh guestFn_jset)s s t hp(w_log w)(w_wr w)key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y19 s en).
{ intros k Mem;rewrite G;cbn[YwA List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4N s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeFd s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg3X start s en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_&_&_&_&_&_&Room&_).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(Yth start fin t Frame).
exact(Yg30 start en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve
ltac:(change(w2n key+20<=dimword 64);lia)(Yxr(w_bs w)pl rows n(w_log w)bo arr builder(w_ts w)key 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Fit)Call Pre).
Qed.
End QbP7.

Module QbP8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qae Qan QaI Qg6 QuS Qas.
Open Scope N_scope.
Import QanR QlS Qcp QY QU Qbj QjI QanT QeP Qa5 Qaq QZ Qang QjS QbOV Qana QaQ QbOW Qbb Qbd QbQ Qb1 Qad.
Import alignment.
Import QN QT QbOX QSK QuD Qacy QQ QgD QZ QU Qaq Qah Qm1 Qfg Qa5 QfB.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QaW Qbs Qcl QfZ Qbt Qb9 QfL QiM QbA Qbb Qeb QbOa Qaw QRg QAa Qaak Qbg QbL QgB QVj Qa1 QaB Qak QdI.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:Yd4e P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(YDV TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:Yl t=Yl s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yzk(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd4k s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YaD(YDV TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(YjD _ _ _ _ End))(Put en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma Yg3Z s t ret:mapped s ->P s ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(YaD(Yzk(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&ClearRun&Rest).
destruct(Yd4j s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A ClearRun)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ ClearRun);exact A).
destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(frame z t(YjD _ _ _ _ End));exact(set_call u z(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YQ _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem Yg3a s t val ret:mapped s ->P s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_call s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(YjD _ _ _ _ End)).
destruct(Yqd _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd4j b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(frame fin z Exit(Yg3Z en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.

End Commit.
End QbP8.

Module QbP9.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab QAa Qaak Qay Qb1 Qauo QbP6 QbOa Qang QjS Qbt QbP7 Qaaj QbNz QbP8 QAI QVj QdI Qac QanT Qar.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=YaZ s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w/\group s/\YiN start s.
Local Lemma stable:Yd4e P.
Proof.
intros s t Mem G D B(St&Gr&Live&O);split;[exact(Yd4f bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(Ydtr start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(YduT s t);try now rewrite G.
+intros bs off tab _ _(Dom&Field);split;[now rewrite<-D|unfold Yj in*;now rewrite Mem in Field].
+exact O.
Qed.
Local Lemma put s t e1 e2 key val:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->
evaluate(YDV TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M(St&Gr&Own)E1 E2 Run.
split;[exact(Yd4i s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(Yg1g s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_&_&_&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
assert(Dst:eval s(YDW TransactionWrite)=Some(ValWord(w_wr w)))by(eapply YBR;[exact Ts|exact Wr]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with|- YiN _ ?fin=>fin end in exact(Yth start z fin eq_refl(Yg3Y start en z bo arr idx w key val rv pl rows n builder M
(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St)Gr Log Lo Hi eq_refl eq_refl eq_refl Body(Yth start s en eq_refl Own)))end.
Qed.
Theorem Yg3b s t key val ret:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->withdrawal_tables s bo arr idx w ->group s ->YiN start s ->
Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->YiN start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(YO9 u z rv Mu(Yd4d _ _ _ _ _(proj1 H))Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(stable u z Mem G D B H). }
exact(proj2(proj2(Yg3a P key stable(fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi)Empty s t val ret M(conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End QbP9.

Module QbPA.
Import Qaa QbO1 Qar QbR.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN QbOA QYF QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbP5 QbOB QbP9 Qang QanU QjS.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg3c input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry credit_body s ->
let layout:=ActiveLayout pl rows count builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->YiN start s ->YiN start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(Yn _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4W,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(Yn _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.

assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out(Yn _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(Yg3W input ctxt s0 k entry en z(w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D(Yn _ _ _ _ _ _ Out Parent)Enter U P(proj2 Input)ltac:(unfold sourceBase in Lo;lia)ltac:(lia)eq_refl Look(Yth start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye8Y&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YYx YVy b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdVn b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YVy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSh _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwG st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwG mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4Y st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVl b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc1 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybj _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzk(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4k mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
assert(Rb:YiN start b)by exact(Yth start z b eq_refl Rz).
destruct Fm as(Gl&Older);assert(Hn:Yo mid(Yab hp(n2w 56)))by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:YiN start mid).
{ apply(YduU start b mid hp H Dom Ws Bs0 Older Rb).
exact(Ydtv start b mid hp _ H Hn ltac:(lia)(proj2 Range)Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout)mid en bo arr idx w Entry Sm)as Sen.
apply(Yth start f t(eq_trans End(eq_trans Finish(eq_trans(YjD _ _ _ _ R)Exit)))).
exact(Yg3b start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(Yth start mid en Entry Rmid)K Val Ev).
Qed.
End QbPA.

Module QbPB.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN QbOA QYF QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOB QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import QbPA Qang QjS QZR.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg3d input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdraw_credit_call s ->
let layout:=ActiveLayout pl envrows n builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygp rows(n2w j)44) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
evaluate(withdraw_credit_call,s)=(None,t) ->YiN start s ->YiN start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Parent Site)))).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybd s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzk;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
lazymatch goal with|- YiN _ ?fin=>apply(Yth start z fin eq_refl)end.
exact(Yg3c input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path
((complete_tables_at_frame_layout layout)s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(Yth start s en eq_refl Own)).
Qed.
End QbPB.

Module QbPC.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QanV QanY Qagz QcR QanW QanX QeA QanM QG6 QanZ Qanh QjS Qang QbJ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import QfF Qanf QU.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Definition Yg3e f:=bool_decide(f=strlit "create_ether" \/f=strlit "incorporate_tx_into_block").
Local Definition allowed f:=bool_decide(f=strlit "state_fresh_tx") ||returning_frame_reader 8 f||Yg3e f.
Local Definition journal(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.



Lemma Yg3f {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->YiN start s ->YiN start t.
Proof.
intros E Own;destruct Own as[Live Order];pose proof Live as(hp&ws&lo&hi&bs&storage&Ptr&Bound&_).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact(conj Live Order).
lazymatch goal with|- YiN _ ?fin=>
apply(YduU start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);
apply(Ydtv start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all:try(unfold Yo in*;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(intros;reflexivity).
all:match goal with|- ?G=>idtac G end.
Qed.
End QbPC.

Module QbPD.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN QbOA QYF QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOB QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QZR QbPB QbPC QjS QanT Qang.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg3g input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdrawal_iteration s ->
let layout:=ActiveLayout pl envrows count builder in
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
evaluate(withdrawal_iteration,s)=(None,t) ->YiN start s ->YiN start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yym _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yus s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yym _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOg)=_=>set(b:=YOg)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Parent A2)))).
destruct(Ye8a _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya4 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygp rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:YiN start en).
{ destruct(Yth start s b eq_refl Own)as(Lb&Ob);split.
- apply(Ydtr start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(YduT b en);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-Dom|unfold Yj in*;now rewrite Mem in V].
+exact Ob. }
pose proof(Yg3d input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(Ya4 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(Yg3f start mid after _ _ Clear Mid)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply(Yth start z);[reflexivity|]. exact(Yth start last _ Exit(Yth start after last F Cl)).
Qed.
End QbPD.

Module QbPE.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN QbOA QYF QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOB QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QZR QbPD Qang QjS.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg3h input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in
w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
forall s t j,reached withdraw entry(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->YiN start s ->YiN start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out(Yn _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(Yg3g input ctxt s0 k out entry(dec_clock s)mid bo arr idx w rows j n pl envrows count builder D Out Parent Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Log Order Lo Size Live Rows Iw U P Body(Yth start s(dec_clock s)eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Kept).
Qed.
End QbPE.

Module QbPF.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QG QT QJ QDi QVP QVI.
Open Scope N_scope.

Theorem Yg3i input ctxt s0 k entry p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->
reached(Yh guestFn_process_withdrawals)entry p s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(Y8I s bo arr idx w Tables
(YNu input ctxt s0 k entry p s D Root Site))as(Key&Above&_).
rewrite<-Key in Above.
destruct Tables as(hp&a&d&e&_&_&_&_&_&_&_&_&_&Ahead&_);lia.
Qed.
End QbPF.

Module Q1o.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB Qan QcB Qek QkH Qav QbJ Qa9 Qah QaM Qai Qcz Qax Qiq QfM QbH QHj QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD.
Import words.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz Qu0 Qek QaYH QaYJ QzI Qve Qah QaYG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->Ycz s limit ->Ycz t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yp6 s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Import Qanh Qang QjS.
Theorem Yg3j {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YiN start s ->YiN start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y8 s).
{ refine(YkR fresh_tx_site start s Qc1.fresh_tx_call 0(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with|- YiN _ ?fin=>
exact(Yth start z fin eq_refl(YduX start en z v Ms Arenas Exec(Yth start s en eq_refl Own)))end end.
Qed.
End Q1o.

Module QbPG.
Import QVI QVP.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY QRp.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK Qdb QasI Qhm QaIk Qak QaN.
Import alist.
Import QasJ QasK QiQ Qa0 QdY QZB Qds QaZ Qrr QKg QjY Qek QeQ QS0 Q0M Qrm Q0k QZR QarY QYF QWd QeG QbNx Qb1 Qbs.

Import QGN Qic Qar.

Import QLG Qmt Q0l QZM Qez Qdf Qem Qd7 Qh5 QMJ QaZ6 Qaz QbP2 QbPE QbPF Q1o Qang QjS QbOS QuS QdE.
Theorem Yg3k input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_withdrawals)s ->
YFj s bo arr idx ->withdrawal_inputs s pl rows n bs ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->
YHd s bs pl rows n bo arr ->
YcM s hp directory parts records zones ->Y2r s hp bs parts records zones ->
Yv1 directory records zones floor ->w2n arr+128<=floor<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n(YE bs)+64<=w2n arr+128 ->
Ycw parts records zones bs 80 ->
Ycw parts records zones cell 8 ->
Ycw parts records zones keybuf 64 ->
Ycw parts records zones(YE bs)52 ->
YiN start s ->YiN start t.
Proof.
intros D start Out Site O(Pl&Bs&Low&Plend&Rlow&Rend&Rslot&Nslot)U P Run Wcell
InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YaD Qc1.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp&ws&lo&hi&base0&storage&Old&Layout) &Ord).
pose proof Layout as(_&_&Above&BefWs&_&Ws&Registry&Base0&_&_&Storage&_).
rewrite Wcell in Ws;injection Ws as<-. rewrite Bs in Base0;injection Base0 as<-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd&_).
assert(Front:w2n YG<=w2n cell)by lia.
pose proof(Yg3j start s mid M Base Fresh U P New Own)as NewReplay.
destruct(Yg25 start s mid 0 bo arr idx M Base Fresh U P(N.le_0_l _)New O)as(w&suffix&stop&W&Passive).
destruct(YtI start s mid 0 M Base Fresh U P(N.le_0_l _)New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&Sk&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhE _ _ _ _ New);exact Pl).
assert(At:reached(Yh guestFn_process_withdrawals)s(match Yh guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfQ(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.

assert(BodyLoop:reached(Yh guestFn_process_withdrawals)s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAs mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(We:Yg1m suffix stop en bo arr idx w).
{ apply(Yg23 suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)0 D Out(Ye8d input ctxt s0 k out _ b bo arr idx w D Out Here Wb)Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop).
apply N.le_0_l. }
destruct(YaD withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite<-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8d input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(YeFy start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P(N.le_0_l _)New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydj Qc1.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:YDX mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeDi mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg1s b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y4I bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(Complete:Yg1s en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg2G bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)
input ctxt s0 k out rows(w2n n)0 D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop(N.le_0_l _)). }
assert(MergeSite:reached(Yh guestFn_process_withdrawals)s withdrawal_merge en)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)YbA=Some(ValWord keybuf))
by(rewrite(YeCo s en _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye6V en w suffix stop Source)as(pins&Offsets&Pin).
destruct(Yg2h input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite)as(nib&Nib&Nib0).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Nib0).
pose proof(Yg3i input ctxt s0 k s _ b bo arr idx w D(Yn _ _ _ _ _ _ Out Site)BodyLoop Wb)as LogBound.
assert(Replay:YiN start en).
{ refine(Yg3h input ctxt s0 k out s bo arr idx w rows(w2n n)pl rows n(BuilderKeyBuffer keybuf)D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop(conj Wb Group)Rw _ Nw(N.le_0_l _)Loop(Yth start mid b eq_refl NewReplay)).
- now rewrite<-Eq.
- unfold b;apply YaS. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(YE(w_bs w))).
{ destruct(Y8I en bo arr idx w(proj1 We) (YNu input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))as(_&K&_);exact K. }
pose proof(Yg3T input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor
D(Yn _ _ _ _ _ _ Out Site)MergeSite(proj1 We)MergeKey ArrB Align Fit Front Before Nib ltac:(lia)Offsets U P Merge
(proj1(proj2(proj1 Complete)))Pin(proj2 Complete)ltac:(lia)ltac:(lia)ltac:(lia)Replay)as After.
eapply(Yth start x);[reflexivity|].
exact(Yth start fin x(YjD _ _ _ _ Done)After).
Qed.
End QbPG.

Module QbPH.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagq Qago Qb5 QG QN QT QJ Qaf Qao Qa2 Qab QQ Qcn Qde Qai Qcz QkH QaS QaO Qad QcG QcY Qeq Qax Qeu Qac Qan Qc1 Qam Qau Qaj QbH Qiq QfM Qav Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QanU QanT Qah Qm1 QaYG Qa9 QkH Qagr.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QanV QanY Qagz QcR QanW QanX QeA QanM QG6 QanZ Qanh QjS Qang QbJ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Import QU QaT Qdn Qrm Qaag Qac.
Import extra.
Import finite_map.
Example withdrawal_unique_call:
YeZ(Qdn.invokes_name(strlit "process_withdrawals"))QG.entry_call=[YiU].
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3l {F}(start caller:state 64 F)site args body ls rt pl:
code start=Yi ->reached QG.entry_call start site caller ->
YN site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->
Ya caller(strlit "pl")pl ->
site=YiU/\args=[Var Local(strlit "pl")] /\body=Yh guestFn_process_withdrawals/\
Ya(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:Qdn.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(Yc5 _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_& <-). destruct Enter as(vs&Args&Found&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
rewrite(YP _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Found)as(m&E&Arg& ->);injection E as<-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End QbPH.

Module QvQ.
Import QcR Qmt Qic Qdf Qd7 Qem Qaz QaC Qkp Qre Qek Qad QaO.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT Qaf QJ QU QQ QG Qai QaV Qdb Qay Qau Qrm QbV Qaa Qaj Qab Qac QRp.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QS0 QeQ QDi Qcr Qjw.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import Qtf QZZ QVr QbPG Qang QjS QbPH QsH QeA Qb5 Qao Qa2.
Definition YU0 f:=YduY f&&negb(bool_decide(f=strlit "process_withdrawals")).
Theorem Yg3m input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YaV b ->
(forall s ws,lreach YaV b YiU s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
YiN start s ->YeaK s ws) ->
YlC YaV b(YiN start)YU0 ->
YlC YaV b(YiN start)YduY.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold YU0;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Here))as At.
assert(Is:site=YiU).
{ assert(Hit:Qdn.invokes_name(strlit "process_withdrawals")site=true)
by(destruct site;cbn[YN]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(QaT.Yc5 _ _ _ _ _(proj1 M)At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(Yth start(Yl caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper&cell&lo&hi&base&row&Old&Layout) &_).
pose proof Layout as(_&_&_&_&_&Ws&_).
destruct(Supply caller cell Here Ws Pre)as(bo&arr&idx&pl&rows&n&bs&Journal& (Pl&Fields) &Index&
hp&directory&parts&records&zones&keybuf&floor&
Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
destruct(Yg3l start caller YiU args body ls rt pl(proj1 M)At Calls Enter Pl)as(_&Args& -> &Arg).
destruct(YR0 YeaJ YiU start caller 0 withdrawal_after_block_record M(Yae _ _ _ D)U P At(N.le_0_l _))as(b0&out&_&Out&_&CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(YbK _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:QeQ.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:Yl en=Yl caller)by(reflexivity).
pose proof(Yt1 caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs/\w2n bs+80<=w2n hp).
{ pose proof Fields as(_&PlBase&PlEnd&_).
pose proof(proj1 Block)as(base1&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))base1 len R)as(_&_&Top).
lia. }
pose proof(YeCE caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl
pl rows n bo arr parts records zones(proj1 Dir)Index Views)as V.
pose proof(YeCD caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl
pl rows n bo arr(proj1 Dir) (proj1 E)eq_refl eq_refl Index)as I.
apply(Yth start z(Yl z)eq_refl).
exact(Yg3k input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor
D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg
(Yth start caller en Same Pre)).
Qed.
End QvQ.

Module QbPI.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf Qa2 QQ Qac Qb5 Qrm Qdq Qdw Qev Qel QdZ Qch Qbo Qaa Qag Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRD:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Lemma Yg3n {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s YiU caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiU caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(YfB withdraw_name a s YiU caller[Var Local(strlit "pl")]Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Definition Yg3o {F} root(start s t:state 64 F):=
exists en z v,reached root start sysbody en/\Yl en=Yl s/\
evaluate(sysbody,en)=(Some(panSem.Return v),z) /\Yl t=Yl z.
Lemma Yg3p {F} root(start s caller:state 64 F)args tail:
let site:=Seq(panLang.Call(Some(None,None))YcRD args)tail in
code start=Yi ->reached root start site s ->lreach site s YiU caller ->
exists t,evaluate(panLang.Call(Some(None,None))YcRD args,s)=(None,t) /\Yg3o root start s t/\ locals t=locals s/\reached root start tail t/\lreach tail t YiU caller.
Proof.
intros site C At Path.
destruct(Yg3n s caller(panLang.Call(Some(None,None))YcRD args)tail eq_refl Path)as(t&Run&Rest).
destruct(Yc1 s t None YcRD args Run)as(body&ls&rt&v&z&Enter&Eval&Exit&Loc).
assert(Fn:FLOOKUP Yi YcRD=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End QbPI.

Module QbPJ.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf Qa2 QQ Qac Qb5 Qrm Qdq Qdw Qev Qel QdZ Qch Qbo Qaa Qag Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRD:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Import QcH QcD QbPI Qa1.
Theorem Yg3q {F}(start b caller:state 64 F):
mapped start ->reached QG.entry_call start YaV b ->
lreach YaV b YiU caller ->
exists a h v,evaluate(Yj2,b)=(None,a) /\Yg3o QG.entry_call start b a/\locals a=locals b/\
reached QG.entry_call start YoU a/\
reached QG.entry_call start Yjl h/\
memory h=memory a/\globals h=globals a/\memaddrs h=memaddrs a/\be h=be a/\
FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\
evaluate(Ygr,h)=(None,v) /\Yg3o QG.entry_call start h v/\locals v=locals h/\
reached QG.entry_call start YhJ v/\lreach YhJ v YiU caller.
Proof.
intros M Outer Path.
destruct(Yg3p QG.entry_call start b caller YkN YoU(proj1 M)Outer Path)
as(a&Beacon&First&L&At&Rest).
destruct history_prefix_shape as(Shape&_&Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad&_)|(q&m&Edge&R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in*end.
destruct(Yg3n u caller YC4 Yjl eq_refl R)as(h&Hash&Later).
assert(Cs:code u=Yi)by exact(YP _ _(proj1 M)_ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&Byte&_).
pose proof(Yf5 _(@Yg5 F)_ Pure u h None Cs Hash)as MG.
assert(HAt:reached QG.entry_call start Yjl h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply Yvb;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(Yg3p QG.entry_call start h caller YcvN YhJ(proj1 M)HAt Later)
as(v&History&Second&Lv&Last&Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _(conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(YeG(strlit "pl")(YC4,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End QbPJ.

Module QbPK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcc QVr QeQ Qrm QmK Qb0 Qam QcH QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeD Qcr Qd6 QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import Qwt Qel QdZ Qa2 Qao.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation operand:= ([Var Local(strlit "pl")]).
Lemma Yg3r {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s YiU caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiU caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(YfB withdraw_name a s YiU caller operand Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Lemma Yg3s {F}(s caller:state 64 F)bo arr pl rows n bs cell:
mapped s ->lreach Yfp s YiU caller ->
Ya s(strlit "pl")pl ->YbP s bo arr pl rows n bs cell ->
YeaK caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq YiU(Seq panLang.Skip request_site)).
destruct(Yg3r s caller YM4(Seq panLang.Skip wsite)eq_refl R)as(u&Run&Rest).
destruct(Yg3r u caller panLang.Skip wsite eq_refl Rest)as(v&Sk&Last);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad&_)|[Left|(post&Do&Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
apply(YeaL caller bo arr pl rows n bs cell).
+exact(eq_trans(YeG(strlit "pl")(YM4,s)eq_refl _ _ Run(or_introl eq_refl))Pl).
+exact(YeaM s caller bo arr pl rows n bs cell M Run State).
- pose proof(YfB withdraw_name _ _ _ _ operand Right(conj eq_refl eq_refl))as Bad.
change(List.In(operand:list(exp 64)) [])in Bad;contradiction.
Qed.

Theorem Yg3t {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->
(forall en last v,reached QG.entry_call start Yal en ->evaluate(Yal,en)=(Some(panSem.Return v),last) ->
YbP en bo arr pl rows n bs cell ->YbP last bo arr pl rows n bs cell) ->
reached QG.entry_call start(Seq Yek Yfp)entry ->lreach(Seq Yek Yfp)entry YiU caller ->
Ya entry(strlit "pl")pl ->YbP entry bo arr pl rows n bs cell ->YeaK caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(Yg3r entry caller Yek Yfp eq_refl R)as(fin&Run&Tail).
assert(Loop:reached QG.entry_call start Yek entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached QG.entry_call start Yfp fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(Yg3s fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End)Tail).
- exact(eq_trans(YeG(strlit "pl")(Yek,entry)eq_refl _ _ Run(or_introl eq_refl))Pl).
- refine(YeCR start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _)Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End QbPK.

Module QbPL.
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
Import Qcc Qre QVr QeQ Qwt Qrm QmK Qb0 Qam QcH QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeD Qcr Qd6 QaS QuB Qem Qdf QqK Qac QPl Qbo Qay Qdb Qbl Qdq Qev Qdw Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import QbPK QEV Qel Qa2.
Theorem Yg3u {F}(start s caller:state 64 F)bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->
(forall en last v,reached QG.entry_call start Yal en ->
evaluate(Yal,en)=(Some(panSem.Return v),last) ->
YbP en bo arr pl rows n bs cell ->YbP last bo arr pl rows n bs cell) ->
reached QG.entry_call start YhJ s ->lreach YhJ s YiU caller ->
Ya s(strlit "pl")pl ->YbP s bo arr pl rows n bs cell ->
YeaK caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yg3r s caller panLang.Skip _ eq_refl R)as(u&SkipRun&Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
assert(Root1:reached QG.entry_call start(Seq Qc1.fresh_tx_call(Seq YsW Yzn))s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(Yg3r s caller Qc1.fresh_tx_call(Seq YsW Yzn)eq_refl Ru)as(v&Fresh&Rv).
assert(Root2:reached QG.entry_call start(Seq YsW Yzn)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(YeCS start s v 0 bo arr pl rows n bs cell M B U P
(N.le_0_l _)FreshAt Fresh Catalog)as PostFresh.
destruct(Yg3r v caller YsW Yzn eq_refl Rv)as(t&Anc&Rt).
assert(Root:reached QG.entry_call start Yzn t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(YeaN v t bo arr pl rows n bs cell(path_mapped _ _ _ _ M Root2)Anc PostFresh)as Ct.
assert(Plt:Ya t(strlit "pl")pl).
{ unfold Ya in*.
pose proof(YeG(strlit "pl")(YsW,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(YeG(strlit "pl")(Qc1.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }

destruct(lreach_first _ _ _ _ Rt)as[(Bad&_)|(q&m&E&Next)];[discriminate Bad|].
change Yzn with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yek Yfp)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad&_)|(q&m&E2&Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in*end.
assert(LoopAt:reached QG.entry_call start(Seq Yek Yfp)entry)
by(eapply reached_child;[eapply reached_child;[exact Root|apply Yvb;exact E]|apply Yvb;exact E2]).
assert(Loop:reached QG.entry_call start Yek entry)
by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:Ya entry(strlit "pl")pl)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(YyP t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(Yg3t start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End QbPL.

Module QbPM.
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
Theorem Yg3v input ctxt s0 k b sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbP b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(Yn _ _ _ _ _ _ At Body)as Sys.
destruct(YeHB input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)
as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&
hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YfG start b b'(proj1 M)At At')as<-.
destruct(Yduy input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)
as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YfG start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(Ymz input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(YyP first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows/\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QbPM.

Module QbPN.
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

Import Qlr Qanu Qana QuS QVr QbPI QbPJ QbPL QbPM Qa2 Qrm Qev Qdq Qah Qm1 Qb0 Qcr QaS Qam Qax Qad.
Theorem Yg3w input ctxt s0 k b caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->lreach YaV b YiU caller ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
(forall bo arr pl rows n bs cell t,evaluate(Yj2,b)=(None,t) ->Yg3o YaV b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP b bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjl s ->evaluate(Ygr,s)=(None,t) ->Yg3o QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yal s ->
evaluate(Yal,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell) ->
forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->YeaK caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(Yg3q start b caller M Outer Path)
as(a&h&v&RunBeacon& (first&end1&rv&First&Frame1&Run1&Exit1) &L1&At&HAt&Mem&Gl&Dom&Byte&Pl0&RunHistory& (second&end2&ret&Second&Frame2&Run2&Exit2) &L2&Last&Visit).
destruct(Yg3p YaV b b caller YkN YoU(proj1 Mb)(reached_root _ _)Path)
as(a' &LocalRun&Returned&_).
change(evaluate(Yj2,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as<-.
pose proof Returned as(f&z&r&LocalFirst&_).
destruct(Yg3v input ctxt s0 k b f D Outer LocalFirst U P)
as(bo&arr&pl&rows&n&bs&ws&Wb&Pl&Front&Before&Cb).
assert(Stable:keeps_key(strlit "ws")Ynj YaV=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mb)Stable(Yac _ _ _ _ Path))),Wb in Ws;injection Ws as<-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h0&key&log&owner&tab&Ha&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yo in H,Ha;rewrite H in Ha,Alloc;injection Alloc as<-.
assert(Ch:YbP h bo arr pl rows n bs ws).
{ apply(YeCP a h bo arr pl rows n bs ws hp hp(path_mapped _ _ _ _ M At)H
ltac:(unfold Yo;now rewrite Gl) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory(ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2))))))Wb Pl Before Ch)as Cv.
apply(Yg3u start v caller bo arr pl rows n bs ws M(Yae _ _ _ D)U P(fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before)Last Visit).
- unfold Ya in*;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End QbPN.

Module Qxl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafh Qafj Qafk Qb5 QSc QaO Qgz Qad QZ QfS QeU Qhk QafM QaRv Qan QdE Qaa QJ Qao Qa2 Qb0 Qcn QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcU QcG QcY Qeq Qax QQ7 QPt QgJ QfD Qaf Qaa Qel Qa7 QT Qau Qafl Qafm QPT Qak QcX QdR QaO Qagl Qagm Qagn QtS QaN QmY Qafn Qago Qagp Qagk QafG QOJ Qagu Qagv Qfg Qeu QeA QbNs Q8X Qaz QbNt QbOT Qde QWe Qrm Qai Qaq Qasa QasP QDi QbOU QbV QCA QbOS QcB Qan QdZ Qd0 Qiz QY QgB Qev Qdq QvQ QbPN QbPM QVr QbPI Qdw Qah Qm1 Qcr Qgx Qa9 Qc8 QjS QsH Qcc Qam.
Definition Yg3x {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell t,evaluate(Yj2,b)=(None,t) ->Yg3o YaV b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP b bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjl s ->evaluate(Ygr,s)=(None,t) ->Yg3o QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yal s ->
evaluate(Yal,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell).
Definition Yg3y {F}(start:state 64 F):=forall b u,
reached QG.entry_call start YaV b ->lreach YaV b YiU u ->
exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\YeaK u cell.

Theorem Yg3z input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
(forall b,reached QG.entry_call start YaV b ->Yg3x start b) ->
Yg3y start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YP _ _ C _ _ Outer)as Cb.
destruct(Yg3p YaV b b u YkN YoU Cb(reached_root _ _)Path)
as(a&LocalRun& (f&z&r&First&_) &_).
destruct(Yg3v input ctxt s0 k b f D Outer First U P)
as(bo&arr&pl&rows&n&bs&ws&Wb&_).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _ Cb
(eq_refl:keeps_key(strlit "ws")Ynj YaV=true)(Yac _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon[Hist Tx]];exists ws;split;[exact Wu|].
exact(Yg3w input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.








Theorem Yg40 input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YaV b ->Yg3y start ->
YlC YaV b(YiN start)YU0 ->
YlC YaV b(YiN start)YduY.
Proof.
intros D start U P Outer Cats Other;apply(Yg3m input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell&Name' &Cat);rewrite Name in Name';now injection Name' as<-.
Qed.
End Qxl.

Module QbPO.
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

Import QaX Qb4 Qi5 Qh7 Qqx QgA Qd9 QD8 QeV QjR.

Lemma Yg41 {F}(origin s:state 64 F)ev rec site f args cost:
YrE f=Some cost ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
forall p ls rt r z,YPQ origin s ev rec/\Yeb origin s ev rec ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
YPQ origin z ev rec/\Yeb origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z(Live&Watch)Entry Body Good.
split;[exact(Yesj origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a(Observe&Other);rewrite<-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(Y9V ev rec a Gap Observe)as Away.
pose proof Entry as(vs&Args&Look&_);set(en:=set_locals ls(dec_clock s))in*.
unfold YrE in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QD8.YE2 Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YCi en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp v Ev Read Body)as(_&_&Cells).
exact(Cells a(YTL ev a 16 Away Roof ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YOG en z tag ex(proj1 M)Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(proj2(YwW en z ev v(proj1 M)Ev ltac:(lia)Body)).
unfold YaxR in Away;lia.
Qed.
End QbPO.

Module Q89.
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

Import Qi5 Qd9 QD8 QeV QjR.


Import QbPO Qj8 QgA Qh7 Qqx Qro Qb3 QVb Qqm Qbz QwH QaX Qc4 Qb4 QCi QCZ QbB.

Lemma Yg42 {F}(s:state 64 F)ev rec f args cost p ls rt r z:
YrE f=Some cost ->mapped s ->YH ev ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
Yuo s ev rec ->Yuo z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*;unfold YrE in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QD8.YE2 Look)as ->.
exact(Ye13 en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(YwW en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yq by lia;lia).
destruct Bank as(base&cap&top&B&C&T&Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.

Lemma Yg43 {F}(s t:state 64 F)ev rec(b:word 8):
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ybi s ev 16<YtP(w2w b) ->eval s Yaq=Some(ValWord(w2w b)) ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros M Fr Gap(St&Bank&Record)Short Fetch Run;apply(Y5a s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=Ya0 s(w2w b))in*.
set(P:=fun x:state 64 F=>(YPQ s x ev rec/\Yeb s x ev rec) /\Yuo x ev rec).
assert(Data:forall x y,Yy y=Yy x ->P x ->P y).
{ intros x y Eq((Live&Watch) &B);split;[split;[exact(Ye3W s x y ev rec Eq Live)|]|exact(Ydh3 x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(Yesi ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live&B)Entry Call Good;split.
- exact(Yg41 s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yg42 x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live&_) &Watch) &B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e&c&E&C&Fe&Low&G&Old).
unfold YF in E;rewrite(proj1 St)in E;injection E as<-;rewrite(proj1(proj2 St))in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yj z rec i=Yj s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold Yaa;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yj z rec 48));
change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yj z rec 56));rewrite !W by lia;exact Old.
Qed.
End Q89.

Module QAu.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QkN QLn QxX QVo QU3 QCZ QCi QdK QmD QG Qai Qxv Qaj Qau QQ QT QN.
Open Scope N_scope.

Import QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm.

Definition Yg44 {F}(s:state 64 F):=exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\YtV s b.

Lemma Yg45 {F}(s t:state 64 F)ev rec j:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some j ->
~YbS s t j ->Y8 s ->Yg44 s ->Ydw s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _(pc&b&Pc&Fetch&child&Active&Short).
unfold YF in Active;rewrite(proj1(proj1 L))in Active;injection Active as<-.
destruct(YnJ s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yg43(Ybm(Ya5 s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(Yrf s u t ev rec(f_equal(@Yy _)End)Seen).
Qed.

Definition Yq5 {F}(s t:state 64 F)j:=YfVU s t j/\
(YbS s t j \/ ~Yg44 s).
End QAu.

Module QnX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZb Qe3 QXp Q0x QWM QcR QdK Qap QAu QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai QaL Qdk QbX Qag Qaf Qqv QNs QNJ Qah Qce QVo QCi.
Open Scope N_scope.
Definition Yg46 {F}(en:state 64 F)msg addr:=
forall te count,Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->
forall entry,reached YaY en Ycs entry ->forall site s f args b ls rt,
reached Ycs entry site s ->YN site f args ->YbpA f=true ->f<>strlit "keccak256" ->
QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
End QnX.

Module QbPP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.

Import Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba.
Import asm.
Import extra.
Import Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0.
Import QbCa QbCe QbCd Qa8v QyK QdP QeF Qeo QeV Qbq QaU QbCM QJs Qcg Qbw QD8 Qam Qa3 ProtectedGlobal QiZ QkF Qao Qoy Qd4 Qo2 QQx QN3 Qag.
Import QDe Qfd QeJ QCY Qyg Qaw Qba QbCl QbCb Qac Qiu QaB Qay Qjo Qdl QbU.
Lemma Yg47 {F} root(start origin s t:state 64 F)ev rec key q rv:
let node:=DecCall key quad(strlit "stack_pop")[]q in
mapped start ->YH ev ->w2n rec+104<=w2n ev ->reached root start node s ->
Yjm origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->
exists x z,reached root start q x/\Yjm origin x ev rec/\spendable x ev=spendable s ev/\
evaluate(q,x)=(Some(panSem.Return rv),z) /\Yl t=Yl z.
Proof.
intros node M Fr Gap At Live E.
destruct(YeN root start s t _ _ _ _ _ rv At E)as(vs&p&ls&rt&val&mid&last&A&Look&_&Run&Visit&Tail&End&_).
assert(Enter:QJ.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(Yao4 _ _ _ _ _ _ _ _ E)]]).
assert(Here:YN node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(YfOA root start origin ev rec node(strlit "stack_pop")[]M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(YfLl root start ev rec(spendable s ev)M Fr node(strlit "stack_pop")[]eq_refl Here s p ls rt _ mid At(conj(proj1(proj1(proj1 Live)))eq_refl)Enter Run I)as(_&Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(YDl origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition Yg48 f:=Ydr(map strlit["stack_pop";"pc_add"])f.
Import QbCp.
Lemma Yg49 wide:Yj3(YfOM wide)Yg48(YfOP wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QP7.
Lemma Yg4A {F} wide(origin s x t:state 64 F)ev rec cur gas rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YfO2 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached(YfOL wide)s(YfOP wide)x ->Yjm origin x ev rec ->
evaluate((YfOP wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>Yjm origin y ev rec/\spendable y ev=spendable x ev).
assert(T:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _(B&A);split;[exact(YDl origin u v ev rec D B)|].
unfold spendable,Qba.Ybi,Yj;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,Yg48 f=true ->YN site f args ->YcE(YfOL wide)s P site f args).
{ intros site f args H Here u p ls rt r z Hit(B&Bal)Enter Run Good.
assert(S:YfO8 f=true)by(apply Ymc in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:Yzb f=true)by(apply Ymc in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(YfOA(YfOL wide)s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(YfLl(YfOL wide)s ev rec(spendable x ev)M Fr site f args N Here u p ls rt r z Hit(conj(proj1(proj1(proj1 B)))Bal)Enter Run Good)). }
assert(W:forall q,(YfOM wide)q=true ->YdW(YfOL wide)s P q).
{ intros q Mark u r v Hit(B&Bal)Step Good.
destruct(YfOT wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K&G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(YAa(YfOL wide)s P T Yg48 Helpers M(YfOM wide)W
(YfOP wide) (Yg49 wide)x _ t At(conj Live eq_refl)E I)).
Qed.




Import Qb19.
Local Opaque evaluate Yi guestAst.
Lemma Yg4B {F}(s:state 64 F) (base:word 64)args p ls rt:
mapped s ->QJ.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->
FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(YeiO s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base
[(strlit "start",quad);(strlit "size",quad)]One(Yh guestFn_charge_with_memory)One p ls rt
(proj1 M)eq_refl eq_refl ltac:(vm_compute;reflexivity)Enter).
Qed.

Theorem Yg4C {F} wide(s t:state 64 F)ev rec cur gas rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjm s s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YfO2 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate((YfOL wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite YfOS in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(Yg47(YfOL wide)s s s t ev rec(strlit "start")(YfOR wide)rv M Fr Gap
ltac:(rewrite<-YfOS;apply reached_root)Live FirstRun)as(x&z&At1&L1&Bal1&End1&Z1).
destruct(Yg47(YfOL wide)s s x z ev rec(strlit "value")(YfOQ wide)rv M Fr Gap
At1 L1 End1)as(y&u&At2&L2&Bal2&End2&Z2).
unfold YfOQ in End2,At2.
destruct(YaD(YfOO wide) (YfOP wide)y u rv eq_refl End2)as(after&Charge&End).
assert(Visit:reached(YfOL wide)s(YfOP wide)after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold YfOO in Charge.
destruct(YbC _ _ _ _ _ Charge I)as(vs&pc&ls&rt&val&mid&A&Look&Exec&_& ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in*end.
assert(Enter:QJ.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply Yet9;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(YfO7 s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(Yg4A wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit
(YDl s mid _ ev rec eq_refl B3)End)as Bal3.
destruct(YfMz y argv pc ls rt My Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply Yg4B;[exact My|exact Enter]).
rewrite Three in Base;injection Base as<-.
destruct L2 as(B&Buf&Arena).
pose proof(proj1(YfMu(set_locals ls(dec_clock y))mid val ev rec(n2w 3)
a b c d h i j k My Fr Buf(proj1(proj1 B))Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End QbPP.

Module QbPQ.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QJs QwH QbCW Qgw Qu5 QDS Qgn QKI QbCj QbCf QN3 QbM Qav Qsg QbPP QDe Q4w QE0 QbCp QP7.
Theorem Yg4D {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:
w2n b=Y5z wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjm s s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YfO2 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YsU s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit(pc&z&rv&Pc&Fetch&Grade&Body&End).
set(en:=Ya0(Ybm(Ya5 s)pc)(w2w b))in Body.
assert(Route:exists cost,Ygc(w2w b:word 64)dispatcher=Some(cost,Some(Yld(YfOV wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply YfOW. }
destruct Route as(cost&R);destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
pose proof(YfOX wide)as Fn.
destruct(YaT7 _ _ en z rv(proj1 M) (Yxk _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(Yg4C wide(set_locals FEMPTY(dec_clock en))last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qba.Ybi,Yj;rewrite Mem;exact Debit.
Qed.

Theorem Yg4E {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:
w2n b=Y5z wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjm s s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YsU s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros;eapply(Yg4D wide s t b price ev rec cur gas);eauto;now left. Qed.
End QbPQ.

Module QbPR.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QuA Q4T QAf Qkn QKL Qr7 Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QCi QN3 QbM QCZ Qlx QbPQ QE0 Qff.
Theorem Yg4F wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->YgD start ->reached QG.entry_call start Yca s ->
mapped s ->YlM s ->clock s<>0 ->evaluate(YV,dec_clock s)=(None,t) ->
YsU(dec_clock s)t e ->source_work YI YV(dec_clock s)=Some j ->
~YbS(dec_clock s)t j ->YfVN wide(dec_clock s) ->
Yze d s=Some n ->exists depth,YcBo depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(YfFz _ _(YfUe input ctxt s0 k D Banks Sites s At On Tick))
as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(YgW start M0(Yae _ _ _ D)(YgY _(proj1 M0)Sites))as(U&P).
pose proof(Ymq start s Yca 0 M0(Yae _ _ _ D)U P eq_refl At(N.le_0_l _))as Arena.
destruct(YfVQ wide(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YHZ(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr&Pc0&B0).
set(byte:=(n2w(Y5z wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(Y5z wide))by(destruct wide;reflexivity).
rewrite<-ByteCast in B0.
assert(Em:Ybh s)by exact(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y0Z(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YD3(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(Ykv(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=Y5z wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0&Al&Checked).
destruct(YfVP wide(dec_clock s)ev rec Fr(proj1 Live)Buf0 Al Checked)as(cur&gas&Len&Gas&Cap&Align&Roof).
pose proof(Yg4D wide(dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap
(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena))Len Gas Cap Align Roof Event)as Debit.
unfold Y0Z;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfUg(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfUj(Ybm(Ya5(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(Ykv(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+unfold Y0Z;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfVF(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfVD(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.

Theorem Yg4G wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->YgD start ->reached QG.entry_call start Yca s ->
mapped s ->YlM s ->clock s<>0 ->evaluate(YV,dec_clock s)=(None,t) ->
YsU(dec_clock s)t e ->source_work YI YV(dec_clock s)=Some j ->
~YbS(dec_clock s)t j ->Y7R wide(dec_clock s) ->
Yze d s=Some n ->exists depth,YcBo depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(Yg4F wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC
(YfVO wide(dec_clock s)Mem)).
Qed.

Theorem Yg4H wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->YgD start ->reached QG.entry_call start Yca s ->
mapped s ->YlM s ->clock s<>0 ->evaluate(YV,dec_clock s)=(None,t) ->
YsU(dec_clock s)t e ->source_work YI YV(dec_clock s)=Some j ->
~YbS(dec_clock s)t j ->YfVM wide(dec_clock s) ->
(forall ev,YF s ev ->Yad s ev/\Ydy s ev) ->
Yze d s=Some n ->n<=200000001 ->exists depth,YcBo depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(Yg4G wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf(Ye4T s ev d n Active Align Input Limit)).
Qed.
End QbPR.

Module QbPS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN QQa Qa63 QTw QCC QUl QbF QGx QOR QbY.
Definition Yg4I {F} root(start:state 64 F) (credit:N):=
(forall s t b k,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->
YsU(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->YayV s) /\
(forall s t b,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->Yaxi b=true ->
YayJ(dec_clock s)t b ->YayW(Yl s)) /\
(forall s t e n,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->YsU(dec_clock s)t e ->
YayR e ->Yft s n ->n<=credit ->exists m,Yft t m/\m<n).
Lemma Yg4J {F} root(start:state 64 F)credit:Yg4I root start credit ->Ye4V root start credit.
Proof.
intros(Basic&Rejected&Other)s t n Site M On Fuel Pot Bound Run Active.
destruct(QaE.YaN YI YV(dec_clock s))as(j&W).
destruct(YHZ(dec_clock s)t j Run W)as[Clean|Live].
{ exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(YayK(dec_clock s)t j(proj1 M)Run W)as[Cleanup|[(b&k&Returned)|(b&k&h&Failed&Path)]].
- exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|Rest].
+exact(YayH s t b k n(proj1 M)Known(YayY s Live(Basic s t b k Site M On Fuel Run Active Returned Known))Pot Returned).
+apply(Other s t(opcode_returned b k)n Site M On Fuel Run Active Returned);[split;[exact(Yaxk(dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(Yaxi b)eqn:B.
+apply(YayQ(dec_clock s)t b n(proj1 M) (YayZ(Yl s)Live(Rejected s t b Site M On Fuel Run Active B Path))).
*exact(YQQ s(dec_clock s)n eq_refl eq_refl Pot).
*exact B.
*exact Path.
+exact(Other s t(opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End QbPS.

Module QwL.
Import Base.
Import QhA.
Open Scope N_scope.







Import Qcy.

Definition Yg4K:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.

Theorem Yg4L:
YdhO YT2=Some Yg4K.
Proof. vm_compute;reflexivity. Qed.
End QwL.

Module Q3r.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QuA Q4T QAf Qkn QKL Qr7 Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QCi QN3 QbM QCZ Qlx QbPQ QE0 Qff QbPR QbPS QwL QhA Qnh.
Import Submission.
Import Challenge NatE SubmissionModel.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN QQa Qa63 QTw QCC QUl QbF QGx QOR QbY.
Definition Yg4M {F}(s t:state 64 F):=exists wide j,
source_work YI YV(dec_clock s)=Some j/\~YbS(dec_clock s)t j/\
YfVM wide(dec_clock s) /\forall ev,YF s ev ->Yad s ev/\Ydy s ev.
Definition Yg4N {F} root(start:state 64 F) (credit:N):=
(forall s t b k,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->
YsU(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->YayV s) /\
(forall s t b,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->Yaxi b=true ->
YayJ(dec_clock s)t b ->YayW(Yl s)) /\
(forall s t e n,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->YsU(dec_clock s)t e ->
YayR e ->Yft s n ->n<=credit ->~Yg4M s t ->exists m,Yft t m/\m<n).
End Q3r.

Module QbPT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QP7 Qg1 QN QT QnL QoS QhL QeY Q4w QbCp QQ Qat QaX QaJ Qb4 Qep QbPQ QE0 Qbm QKI QTL Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.










Import Qgw Qsg Qu5 QaF QZ QCZ Q3r Qbz QcA Qba QQa Q4W QarE.




Definition Yg4O {F} (s:state 64 F)(b:word 8):=
exists ev wide a c d h,YF s ev/\w2n b=Y5z wide/\
fst(evaluate(Yh guestFn_stack_pop,Yl s))=Some(panSem.Return(Yi6 a c d h)) /\
w2n(Yaa(memory s)ev 32)<w2n(Yhy a c d h)+(if wide then 32 else 1) /\ wide=true/\ dimword 64+w2n(Yaa(memory s)ev 40)<w2n(Yhy a c d h)+32.



Import QJ QiN QCC Qep QaL Qaa Qbe QaX.
End QbPT.

Module QbPU.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QuA Q4T QAf Qkn QKL Qr7 Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QCi QN3 QbM QCZ Qlx QbPQ QE0 Qff QbPR QbPS QwL QhA Qnh.
Import Submission.
Import Challenge NatE SubmissionModel.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN QQa Qa63 QTw QCC QUl QbF QGx QOR QbY Qbz Q3r Qlx QCZ QY.
Definition Yg4P {F} root(start:state 64 F)credit:=forall s t e n,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->YsU(dec_clock s)t e ->
YayR e ->Yft s n ->200000001<n<=credit ->Yg4M s t ->
(exists ev,YF s ev/\w2n(Yaa(memory s)ev 64)=18446744073709551615) ->
exists m,Yft t m/\m<n.
Theorem Yg4Q input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->YgD start ->Yg4N QG.entry_call start credit ->
Yg4P QG.entry_call start credit ->Yg4I QG.entry_call start credit.
Proof.
intros D start Banks Sites(Basic&Rejected&Other)Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(Yg4M s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(Y1N s n)Pot)as(d&Read).
pose proof Aligned as(wide&j&Work&NC&Fetch&Placed).
destruct(classic(exists ev,YF s ev/\w2n(Yaa(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+destruct(Yg4H wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth&Check).
unfold YcBo in Check;destruct(Yze depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y1N;exists depth;exact Next|now apply N.ltb_lt].
+exact(Saturated s t e n At M On Tick Run End Event Case Pot(conj High Bound)Aligned Full).
- assert(Ready:Y7R wide(dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf&len&Len&Align);split;[exact Buf|].
unfold YKj;apply andb_true_iff;split.
- apply N.eqb_eq;unfold Yaa,Yj in*;change(w2n(theWord(memory s(ev+n2w 32)%w))mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(Yaa(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(Yaa(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(Yaa(memory s)ev 64));change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yg4G wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth&Check).
unfold YcBo in Check;destruct(Yze depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y1N;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End QbPU.

Module QbPV.
Import QCm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai Qcz QBK QyA Q9s Qep QBR Qju Qba QjQ QiN Qbe QaX QbY Qbn Qav Qaqb QbI QCp QQ Qaj Qau QJ Qaf Qaa QN QT QU QKL Qac Qcm QbB Qa4 QbF Qd4 QaL Qab QaJs QTw QqN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qcn Qde QaFf Qb3 Qro QJp Qqm QbP QaF Qcg QY Qy3 Qt7 QbDc QkN QLg Q3r.
Definition Yg4R {F} root(start:state 64 F)credit:=
forall s t e n,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->YsU(dec_clock s)t e ->
YTl e ->YTw e=false ->YS7 e=false ->
Yft s n ->n<=credit ->~Yg4M s t ->exists m,Yft t m/\m<n.

Theorem Yg4S input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->YgD start ->Yg4R QG.entry_call start credit ->
Yg4N QG.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgW start M0(Yae _ _ _ D)(YgY _(proj1 M0)Sites))as(U&P).
assert(Fields:forall s,reached QG.entry_call start Yca s ->YlM s ->clock s<>0 ->
Yaya s/\Ybt4 s/\Y8 s/\Ybh s).
{ intros s Hit On Tick.
destruct(YfUe input ctxt s0 k D Banks Sites s Hit On Tick)
as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
assert(Head:Ye1C s)by(exists ev,rec,tail,root,stack;auto).
pose proof(Ymq start s Yca 0 M0(Yae _ _ _ D)U P eq_refl Hit(N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(YeE input ctxt s0 k QG.entry_call Yca s(strlit "evm_empty")D Hit(or_introl eq_refl))]]].
- intros child r older Ch;destruct(YcBn s child r older Ch)as(d&I);apply YcBe.
exact(proj1(Ye1D s d child r older Head I)).
- intros child r older Ch;destruct(YcBn s child r older Ch)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Ord);apply(YcBi s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(Ye1D s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(Yayc ev rec tail(proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo&_&_&Empty).
apply(Yayd(Yl s)M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(Yr7(Yl s)s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo&Ops&Arena&Empty).
refine(Ye1B s t n M Empty Geo(fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena)_ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
Qed.
End QbPV.

Module QbPW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO Qyp QaEv QaMm Qva QaMl QaMs QaMo QaMj.
Local Opaque guestAst Yi evaluate.
Definition Yg4T(p:prog 64)f:=
YcOH f||bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YcNw).
Example decoder_writer_sites:site_writer_check YcOF(fun _ _=>false)Yg4T decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem Yg4U input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
(forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->YN q g xs ->
List.In g YcO6 ->QJ.entry_call u g xs body loc sh ->YeW body(set_locals loc(dec_clock u))addr) ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(YbRD YcOF(fun _ _=>false)Yg4T decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold Yg4T in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+unfold YcOH in Read;apply existsb_exists in Read as(name&In&Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP Yi(strlit "mpt_fail")=Some([(strlit "code",One)],(Yh guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs&_&Lu&_);pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ en C _ _ Visit)Fn Lu)as ->.
apply(YbRD(fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (Yh guestFn_mpt_fail) (set_locals loc(dec_clock u))addr eq_refl);intros;discriminate.
+apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(YcOC start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold YcOF in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+apply existsb_exists in Fixed as(i&Inside&Eq);apply bool_decide_spec in Eq;subst a.
destruct(YcOT start s u site args _ ls rt i e v(proj1 M)
(YZg input ctxt s0 k D)At Here Enter Visit Val)as(w& ->).
exact(YcOD _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside)Floor Dest).
+apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(Yae7 e u v Scalar Val)as(w& ->);split;[|exact Logic.I].
pose proof(YcOw start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
Qed.
End QbPW.

Module QbPX.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO Qyp QaEv QaMm Qva QaMl QaMs QaMo QaMj QcR QbPW Qci QjD QbU.
Local Opaque guestAst Yi evaluate.
Definition Yg4V:=Eval vm_compute in
List.filter Y0x(subs(Yh guestFn__rlp_validate_items_body)++subs(Yh guestFn_rlp_list_to_slices)).


Definition Yg4W(q:prog 64):=match q with
|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))Yg4V)
|StoreByte _ _=>true|_=>false end.
Definition Yg4X:=Eval vm_compute in grow_preparation 12 YcO6.
Definition Yg4Y:=Ydr Yg4X.
Example rlp_writers_closed:forallb(YaG Yg4W Yg4Y)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma Yg4Z g:List.In g YcO6 ->Yg4Y g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition Yg4a {F}(en:state 64 F)addr:=forall a e u dst v,
List.In(Store a e)Yg4V ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem Yg4b input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
Yg4a(set_locals ls(dec_clock s))addr ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(Yg4U input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ start Cs _ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in*;pose proof(YP _ en C _ _ Visit)as Cu.
pose proof(Yeq _ _ rlp_writers_closed u g xs body loc sh Cu Entry(Yg4Z g In))as Checked.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(YaT _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit)as Listed.
cbn[Yg4W]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p&Ip&Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip(Yn _ _ _ _ _ _ AtBody Hit)Dest Val).
- intros a e st dst Hit;pose proof(YaT _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit);discriminate.
Qed.
End QbPX.

Module QbPY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO Qyp QaEv QaMm Qva QaMl QaMs QaMo QaMj QcR QbPW Qci QjD QbU.
Local Opaque guestAst Yi evaluate.

Import QbPX Qbk QbE1 QI4 QIv Qa0O QaK.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma Yg4c {F}(en:state 64 F)addr:
code en=Yi ->YdM9 push_locals en ->YdM2 en addr ->
YeW Ya8Z en addr.
Proof.
intros C Loc Room;unfold Ya8Z.
apply(YfWW en _ _ _ _ push_locals[]24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en(n2w 24)addr C Room).
Qed.
Definition Yg4d:=Eval vm_compute in List.filter Y0x(subs Ya8U).
Definition Yg4e(q:prog 64):=match q with Store a(Var Local k)=>
match Yyi(strlit "rec")a with Some _=>Ydr(map strlit["after";"end";"top"])k|_=>false end|_=>false end.
Definition Yg4f(q:prog 64):=match q with DecCall k One f[Const n]_=>
bool_decide(k=strlit "rec") &&bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition Yg4g:=Eval vm_compute in grow_preparation 12[strlit "decode_account_from_leaf"].
Definition Yg4h:=Ydr Yg4g.
Example parser_push_cut:
forallb(cut_entry Yg4f Yg4e Yg4h)(functions guestAst)=true/\
Ye7 Yg4f Yg4e Yg4h decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import QaT.
Example push_bindings:YeZ Yg4f decoder_body=[Ya8Z].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb Yg4e Yg4d=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yg4i:=Eval vm_compute in List.filter Y0x(subs(Yh guestFn_rlp_list_to_slices)).
Example parser_store_partition:Yg4V=Yg4d++Yg4i.
Proof. reflexivity. Qed.
Theorem Yg4j {F}(en:state 64 F)addr:
code en=Yi ->
(forall x,reached decoder_body en Ya8Z x ->YdM9 push_locals x/\YdM2 x addr) ->
(forall a e u dst v,List.In(Store a e)Yg4i ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->
Yg4a en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:Ye7 Yg4f Yg4e Yg4h(Store a e)=false).
{ cbn[Ye7 Yg4f];assert(W:Yg4e(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(Yfm _ _ _(proj1 parser_push_cut)_ _ _ _ C(proj2 parser_push_cut)Bad Visit)as(q&x&K&At&R).
pose proof(Yc5 Yg4f _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh&Room).
exact(proj1(Yg4c x addr(YP _ _ C _ _ At)Sh Room)a e u dst v R Dest Value).
Qed.
End QbPY.

Module QbPZ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO Qyp QaEv QaMm Qva QaMl QaMs QaMo QaMj QcR QbPW Qci QjD QbU.
Local Opaque guestAst Yi evaluate.

Import QbPX Qbk QbE1 QI4 QIv Qa0O QaK.

Import alist.
Import QbPY QoO Qpr QaP Qa2 QGR QaT.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma Yg4k {F}(s:state 64 F)x sh v:YdM9 push_locals s ->
push_shape x sh=true ->shape_of v=sh ->YdM9 push_locals(set_var x v s).
Proof.
intros P Ty<- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as<-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma Yg4l {F} p(s t:state 64 F)r:
shape_checked p=true ->YdM9 push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->YdM9 push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(YbFQ x p Check s t r Run Ok)as Same;unfold YIQ in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma Yg4m {F} p(s u:state 64 F)q:
shape_checked p=true ->decls_good push_shape p=true ->YdM9 push_locals s ->
lreach p s q u ->YdM9 push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true/\decls_good push_shape q=true/\YdM9 push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C&G&Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply Yg4k;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(Yg4l _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(Yg4l _(dec_clock s0)_ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(Yg4k(set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition Yg4n(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites Yg4f(fst(snd(snd d)))with[]=>true|_=>YcLt push_shape d&&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb Yg4n(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative(One=One));congruence. Qed.
Theorem Yg4o {F}(en x:state 64 F):
code en=Yi ->reached decoder_body en Ya8Z x ->YdM9 push_locals x.
Proof.
intros C Hit;destruct(YM2 _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ Yg4f Inside eq_refl)as Bad;change(List.In Ya8Z[])in Bad;contradiction.
- pose proof(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ Yg4f Inside eq_refl)as Mark.
pose proof(YP _ _ C _ _ At)as Cs.
destruct Entry as(vs&Args&Look&Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool eqn:OK in Look;[injection Look as<- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg4n in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg4f body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(Yg4m body _ x Ya8Z Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.

Definition Yg4p {F}(en:state 64 F)addr:=
(forall x,reached decoder_body en Ya8Z x ->YdM2 x addr) /\
(forall a e u dst v,List.In(Store a e)Yg4i ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem Yg4q {F}(en:state 64 F)addr:
code en=Yi ->Yg4p en addr ->Yg4a en addr.
Proof.
intros C[Room Slices];apply(Yg4j en addr C);[|exact Slices].
intros x At;split;[exact(Yg4o en x C At)|exact(Room x At)].
Qed.
End QbPZ.

Module QbPa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qae QLc Qa2 QGR QaT QQ QN QJ Qaf Qao Qaa Qaj QI4 QbU QbX Qab QoO QFU QtB QNf Qcv Qdy QG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Definition Yg4r(q:prog 64):=match q with
|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&
match e with
|Var Local t=>bool_decide(t=strlit "total")
|Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off")
|_=>false end
|_=>false end.
Definition Yg4s(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites Yg4r(fst(snd(snd d)))with
|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb Yg4s(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yg4t input ctxt initial k root en u de dv dst v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)root en ->
mapped en ->collect_sites Yg4r root=[] ->
Yg4r(Store de dv)=true ->reached root en(Store de dv)u ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->
misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(YM2 _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(YP _ _(proj1 M)_ _ At)as C;pose proof Entry as(vs&_&Look&_).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg4s in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg4r body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct YeVg as(rf&Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> &P&Len& ->).
pose proof(reached_child _ _ _ _ _ _ At(YeSE _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(YeVi _ u 0 P Len de dv dst v Me
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(intros y shape0 argv tl st Within;
destruct(Ydco input ctxt initial k y shape0 argv tl st Decls
(Yn _ _ _ _ _ _ Origin(Yn _ _ _ _ _ _ Re(Yac _ _ _ _ Within))))
as(hp&Ptr&_&Hi&_);exists hp;split;[exact Ptr|split;[lia|exact Hi]])
Inside D V)as(_&Below&Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n Yz)with scratchStart in Below;lia].
Qed.
End QbPa.

Module QbPb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu QN QJ Qaf Qaa QaM QrR Qkh QVF Qda Qr4 Qdk Qax QiY Qiq Qao QkS.
Open Scope N_scope.
Import QU6 Qnc QaF3 Qa0O QIv QG.
Definition Yg4u(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:
forallb(YaG Yg4u YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yg4v {F}(en st:state 64 F)cap:
code en=Yi ->Yd7 cap(globals en) ->
reached YaY en Ya8Z st ->Yd7 cap(globals st).
Proof.
intros Code Init To.
assert(Prior:Ybq6 en cap 0).
{ intros u sh tail At _;exact(YbqD en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached YaY en p s ->
(Yqc p/\Yd7 cap(globals s)) \/excludes_site Yg4u YlV p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLO _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbqB en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(Yeq Yg4u YlV parser_outside_arena_writers _ _ _ _ _ _ C Enter(YbLQ f In)).
+right;exact(YC7 Yg4u YlV parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaT _ _ parser_outside_arena_writers _ st _ st(YP _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End QbPb.

Module QbPc.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgv QaB QbJ Qad QNf Qcv Qae Qdy QU QT QN QJ Qao Qaf Qa0M QaZ QaD QaK QG Qaw.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import QbE1 QZ QNs QbX QbI Qva Qaj Qam QcR.
Local Opaque guestAst Yi.


Import lemmas.
Import QbE9 Qaio QbEA QbE7 QaCv Qaa Qa2 Qci QjV Qjh QtB QzP.

Import QbEB QXB QZb Q97 Qu9 QNJ Qby QwF Qy9 Qab QbU Qau QJJ Qtm QQ.

Import QbEC QbEF QbE8.

Import QbEG QvB QdZ QA8.
Definition Yg4w:=match YfXa with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition Yg4x:=match Yg4w with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg4y:=match Yg4x with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition Yg4z:=match Yg4x with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg50(k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma Yg51 {F}(s:state 64 F)k i hp dst:Ya s k hp ->
eval s(Yg50 k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[Yg50 eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;
rewrite(proj1 WORD_ADD_0)in E;now injection E. Qed.

Theorem Yg52 input ctxt s0 k en u de dv dst v addr src n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfXa en ->Ya en(strlit "code")src ->Ya en(strlit "code_len")n ->
scratchStart<=w2n addr ->lreach YfXa en(Store de dv)u ->eval u de=Some(ValWord dst) ->
eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:Ya u(strlit "code")src)by(unfold Ya;rewrite(YiH(strlit "code")YfXa en _ u eq_refl L);exact Src).
assert(LenU:Ya u(strlit "code_len")n)by(unfold Ya;rewrite(YiH(strlit "code_len")YfXa en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yg4w)en(Store de dv)u)in L.
apply YgU in L;destruct L as[[Eq _]|(b&ls&rt&h&z&Entry&Run&Sh&Got&L)];[discriminate Eq|].
destruct(YeST h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in*.
assert(HU:Ya u(strlit "h")hp).
{ unfold Ya;rewrite(YiH(strlit "h")Yg4w x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached QG.entry_call start Yg4w x)by
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[Yg4w YfXa Yh guestFn_set_code]in L;fold Yg4x in L.
apply YeD in L;destruct L as[[Eq _]|[L|(y&Hash&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply YgU in L;destruct L as[[Eq _]|(b1&ls1&rt1&eq&z1&E1&R1&Sh1&Got1&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in*.
cbn[Yg4x Yg4w YfXa Yh guestFn_set_code]in L;fold Yg4y Yg4z in L.
apply YeD in L;destruct L as[[Eq _]|[L|(y2&Cond&L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply YFo in L;destruct L as[[Eq _]|(w&Guard&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply YgU in L;destruct L as[[Eq _]|(bs&lsl&rts&sl&zs&Es&Rs&_&_&L)];[discriminate Eq|].
destruct(YfXC x1(n2w 16)addr(YP _ _ C0 _ _ Alloc)
(Ydco input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)
as(base& -> &Bound&Apart).
assert(Sl:Ya u(strlit "sl")base).
{ unfold Ya;rewrite(YiH(strlit "sl")Yg4y _ _ u eq_refl L);
cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold Yg4y in L;apply YeD in L;destruct L as[[Eq _]|[L|(y3&_&L)]];[discriminate Eq| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as<-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+apply YeD in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
pose proof(Yg51 u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;
rewrite Yq in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply YgU in L;destruct L as[[Eq _]|(ba&la&ra&va&za&Ea&Ra&Sha&Gota&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold Yg4z in L;apply YeD in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(Ydcv input ctxt s0 k(strlit "a")_ after addr D Cp
(YP _ _ C0 _ _ Cp)High Copy)as(base&A&Bound&_).
apply YeD in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(Yg51 _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite Yq in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbPc.

Module QbPd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA Qxv QmU Qew QnX QZb Q2z QbPT QbPU Qcy QAu QbPV QwL QkA QkN QbPS Qis QjC QjJ QG Qnh QjS QsH QeA Qb5 Qcn Qau Qaj QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YVt.
Import Qao Qdk Qjt QjU Qtm QjH QY QG QbPX QZb QAu QCk QWM QXp QbZ Qcy QaF QZ Qmp Qap Qa6 QaO QbX Qbq Qaa Qaf QJ QU QbF Qcm.
Import finite_map.
Import QbPZ QbPY QbPa Qa0O QIv Qit QaT QaMm Qyp Qab QbPb QaF3 Qda QaMl Qam QcR.
Example slice_descriptor_marks:forallb Yg4r Yg4i=true.
Proof. reflexivity. Qed.
Import QbEC QbEB QbEG QbE8 QbPc QbI2 QbI3 QbIJ QbII Qmy QbJN QC0.
Definition Yg53 {F} site f b(en:state 64 F)addr:=
f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce")then YfkK(Yh guestFn_increment_nonce)en
else if bool_decide(f=strlit "set_code")then YfkK YfXa en
else if bool_decide(f=strlit "htab_set")then YfjJ site=false ->YfjT site=false ->exists hp r,YK7 en hp r
else if bool_decide(f=strlit "recover_authority")then True else YeW b en addr.

Lemma Yg54 {F}(start en:state 64 F)rec cap:
panSem.code start=Yi ->reached QG.entry_call start YaY en ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->
Yd7 cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(YES _ _ C Depth)as(_&actual&Name&fp&sp&Fp&Sp&Range).
rewrite Cur in Name;injection Name as<-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.

Theorem Yg55 input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaY en ->reached YaY en site s ->
YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
scratchStart<=w2n addr ->Yd7(w2n addr)(globals en) ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(Yn _ _ _ _ _ _ Depth Within)as At.
apply(Yg4b input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Yg4q(set_locals ls(dec_clock s))addr(proj1 Ms));split.
- intros x Push;pose proof Enter as(vs&_&L&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(Yg4v en x(w2n addr)(Qaf.YP _ _(proj1 M)_ _ Depth)Order
(Yn _ _ _ _ _ _ Inside Push))as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
exact(Yg4t input ctxt s0 k decoder_body(set_locals ls(dec_clock s))u de dv dst val addr D
(YbK _ _ _ _ _ _ _ _ _ At Here Enter)Ms
eq_refl((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed)Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP Yi(strlit "increment_nonce")=
Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Yg56 input ctxt s0 k en entry site s f args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaY en ->reached YaY en Ycs entry ->reached Ycs entry site s ->
YN site f args ->QJ.entry_call s f args b ls rt ->
scratchStart<=w2n addr ->Yd7(w2n addr)(globals en) ->
Yg53 site f b(set_locals ls(dec_clock s))addr ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(Yn _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(Yg55 input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(Yn _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YJ8,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(Qaf.YP _ _ C _ _ At)Fn Look)as ->.
exact(Yfo3 input ctxt s0 k _ addr D(YbK _ _ _ _ _ _ _ _ _ At Here Enter)High). }
apply bool_decide_spec in S;subst f;apply(YfkE input ctxt s0 k s args b ls rt addr D Enter
(YbK _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Root Local)Here Enter)High).
destruct(YfjJ site)eqn:Mark;[exact(YfjN input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(YfjT site)eqn:Rec;[exact(YfjU input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(YfWz entry s site args b ls rt
(Qaf.YP _ _ C _ _ Root)Local Here Enter)as(-> &src&n&Src&Len&Small).
pose proof(YbK _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfXc input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(YfkM input ctxt s0 k YfXa _ addr D(Yn _ _ _ _ _ _ Root Inside)High Sites)|intros de dv u dst v;exact(Yg52 input ctxt s0 k _ u de dv dst v addr src n
D(Yn _ _ _ _ _ _ Root Inside)Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(Yg55 input ctxt s0 k en q u xs body loc sh addr D Depth
(Yn _ _ _ _ _ _ Deleg(Yn _ _ _ _ _ _ Inside Visit))Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _
(Qaf.YP _ _ C _ _(Yn _ _ _ _ _ _ Root Local))nonce_declaration L)as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfXG input ctxt s0 k _ addr D(Yn _ _ _ _ _ _ Root Inside)High).
apply(YfXO input ctxt s0 k entry _ addr D Root Inside High
(YfkM input ctxt s0 k(Yh guestFn_increment_nonce)_ addr D
(Yn _ _ _ _ _ _ Root Inside)High Sites)).
intros q u xs body loc sh Visit Call E.
exact(Yg55 input ctxt s0 k en q u xs body loc sh addr D Depth
(Yn _ _ _ _ _ _ Deleg(Yn _ _ _ _ _ _ Inside Visit))Call E High Order).
Qed.
End QbPd.

Module Q7f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNq QRO Qqv Qah Qce QaF Qag Qap QbZ QbM6 QbIM QbIJ QbPd QbI2 QbI3 Qtm QbI8 Qaa QJ Qao Qaf QG QWM QcR QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Yg57 {F}(en:state 64 F):
code en=Yi ->YfkK Ycs en ->
forall site s f args b ls rt,reached Ycs en site s ->YN site f args ->
YbpA f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->
forall addr,Yg53 site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:YfkK b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Inside L)H K E). }
unfold YbpA in Class;apply existsb_exists in Class as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(YfWz _ _ _ _ _ _ _ C Visit Here Enter)as(-> &_);exact Child.
- intros _;pose proof Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _
(YP _ _ C _ _ Visit)nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.

Import QaF6 QU6 Qav QxK.
End Q7f.

Module QbPe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdk Qnc QcP QbE Qck QaEz Qaf Qao QaT Qax Qfa QaL Qam QCW QaF3 Qag Qac Qaa QQ.
Local Opaque evaluate Yi guestAst.
Lemma Yg58 {F}(s t:state 64 F)v:evaluate(Yb9z,s)=(Some(panSem.Return v),t) ->Yy t=Yy s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Yg59 {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start YaY en ->
exists prep,reached QG.entry_call start preparation prep/\reached preparation prep YaY en/\
Yy en=Yy prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Yf8 _ _ _ D P QG.entry_call start en YaY C eq_refl eq_refl Site eq_refl)
as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybpz p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc5 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(Yki _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(Yki _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(Yki _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(Yki _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yy s=Yy u5)by(unfold YbA4 in X5;inversion X5;subst;reflexivity).
assert(G6:Yy u5=Yy u6)by(unfold YbA5 in X6;inversion X6;subst;reflexivity).
assert(G7:Yy u6=Yy u7).
{ pose proof(YP _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9z,One)))by(vm_compute;reflexivity).
unfold Y8l in X7;inversion X7;subst;
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg58 _ _ _ H)end. }
assert(G8:Yy u7=Yy u8)by(inversion X8;subst;reflexivity).
change(Yy s=Yy u8);now rewrite G5,G6,G7,G8.
Qed.
End QbPe.

Module QbPf.
Import QdQ QaL Qai.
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
Import QG QbE Qag.
Import SourceSemantics.
Import lemmas.
Import QY.
Import alignment.
Import QbD Qdn Qmb Qfc Qe3 Qks Qb7.
Import extra.
Import option.
Import QgH.
Import asm.
Import list.
Import alist.
Import Q5r Qfa QlR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QY Qag QaL QJ Qfc QbD.
Import alist.
Import Qaf Qb7 QG QgH Qfa QbE QlR.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qai QdQ Qbz Qks QCW QlR Qdn Qe3 Q6k Qfa.


Import Qdk QbPe Q8P Qb0O QPK QaEz QbE Qmb Qh4 Qaf.
Theorem Yg5A {F}(start depth:state 64 F):
code start=Yi ->reached QG.entry_call start YaY depth ->
exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\
reached preparation prep YaY depth/\Yy depth=Yy prep/\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C At;destruct(Yg59 start depth C At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(Yki _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbE.after_open_site in Ev;inversion Ev;subst.
destruct(Yki _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YPG in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(Yki _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeeh o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN8 YPG=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(Ye9 v Sh)as(child& ->)end.
match goal with E:evaluate(Yfs,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>
exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
End QbPf.

Module QbPg.
Import QdQ QaL Qai.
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
Import QG QbE Qag.
Import SourceSemantics.
Import lemmas.
Import QY.
Import alignment.
Import QbD Qdn Qmb Qfc Qe3 Qks Qb7.
Import extra.
Import option.
Import QgH.
Import asm.
Import list.
Import alist.
Import Q5r Qfa QlR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QY Qag QaL QJ Qfc QbD.
Import alist.
Import Qaf Qb7 QG QgH Qfa QbE QlR.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qai QdQ Qbz Qks QCW QlR Qdn Qe3 Q6k Qfa.


Import Qdk QbPe Q8P Qb0O QPK QaEz QbE Qmb Qh4 Qaf QbPf Qb0Y Qfk QaY Qa7.
Definition Yg5B {F}(start o:state 64 F)msg:=exists en site w,
reached QG.entry_call start Ych en/\Ya en(strlit "msg")msg/\
Yy o=Yy en/\reached Ych en root_open o/\
reached QG.entry_call start site w/\Ya w(strlit "msg")msg/\Yy en=Yy w/\
(site=Ye1 \/(site=YqY(strlit "process_message") /\exists wrapper c sc m,
reached QG.entry_call start Yhm wrapper/\follows_route YYr Yhm wrapper site w/\
In c[Yhe;YcS] /\reached QG.entry_call start c sc/\Ya sc(strlit "m")m/\
Ya wrapper(strlit "msg")m/\Yy wrapper=Yy sc)).

Theorem Yg5C {F}(start o:state 64 F)msg:
code start=Yi ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->Yg5B start o msg.
Proof.
intros C Ro Msg;destruct(YefA start o msg C Ro Msg)as(en&Ren&Men&Gen&Path).
destruct(YbRq _ _ _ _ _ start en msg process_callers C Ren Men)as(site&w&In&Rw&Mw&Gw).
exists en,site,w;do 7(split;[assumption|]).
destruct In as[<-|[<-|[]]];[left;reflexivity|right;split;[reflexivity|]].
destruct(YeF _ _ _ _ start w ordinary_route_checked C Rw)as(wrapper&R&Route).
destruct(Yeei _ _ _ _ _ start wrapper route_callers C R)as(c&sc&m&I&Rc&Mc&Mw' &G).
exists wrapper,c,sc,m;auto 9.
Qed.

Theorem Yg5D {F}(start depth:state 64 F):
code start=Yi ->reached QG.entry_call start YaY depth ->
exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\
reached preparation prep YaY depth/\Yy depth=Yy prep/\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Yg5B start o msg.
Proof.
intros C At;destruct(Yg5A start depth C At)as(prep&o&ls&rt&child&t&msg&P&Path&Same&Ro&E&Run&Bound&Arg).
exists prep,o,ls,rt,child,t,msg;do 8(split;[assumption|]);exact(Yg5C start o msg C Ro Arg).
Qed.
End QbPg.

Module QbPh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qau QA4 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yg5E input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open o ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->Yy depth=Yy t ->Ya o(strlit "msg")msg ->
Yg1N o msg ->
Yj depth child 112=Word msg/\Yg1N depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg(key&hp&H&Sized&Base&End&Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in*.
assert(V:reached QG.entry_call start Yfs en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YWn en t _ Run)as Step.
destruct(Y3l start en(lower+1)Map(Yae _ _ _ D)U P V ltac:(lia))
as(h&fp&sp& (Ptr&_) &_&Cap&_).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(YXI input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field&Keep).
assert(C:code o=Yi)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yap _ _ opening_heap_table(Yfs,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yj;rewrite M;exact Field|].
exists key,hp;split;[unfold Yo;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold Yj;rewrite M,Keep;[exact Slot|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbPh.

Module QbPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qb0T Qbv Qau QmI QZ QaY Qa7 Qpx QJ7 Qi1 QuJ QrA Qfk Qav Qdi Qdn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yg5F input ctxt s0 k sc e w(o:state 64 HostMemory.HostMemory)msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yhe sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->
reached QG.entry_call start Yhm e ->Ya e(strlit "msg")msg ->Yy e=Yy sc ->
follows_route YYr Yhm e(YqY(strlit "process_message"))w ->memory o=memory w ->
exists te,YgX o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YH7 start sc msg lower M(Yae _ _ _ D)Rc U P Time Mc)as(ptr&_&Region&Field).
destruct(Y8s input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te&_&TEnd&MEnd&E&Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(YZP sc e msg Gl Region)as Reg.
assert(C:code e=Yi)by exact(YP _ _(proj1 M)_ _ Re).
change(follows_route(YoZ++[seq_first;conditional_no])Yhm e(YqY(strlit "process_message"))w)in Route.
destruct(YGz _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
assert(Cell:Yj e msg 24=Word ptr)by(unfold Yj;rewrite Mem;exact Field).
destruct(YQK e mid r msg ptr C Me Reg Cell Pre)as(-> &_).
pose proof(Yeeu _ _ _ Tail)as ->.
destruct Reg as(hp&fp&sp&Ptr&Ord&Ext).
destruct(YLG e mid YdI hp fp sp C Ptr Ord Pre)as(_&_&_&Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold Yj;rewrite MemO,Keep,Mem;[exact E|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QbPi.

Module QbPj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qb0T Qau QmI QZ QaY Qa7 Qpx QJ7 Qi1 QuJ QrA Qfk Qav Qdi Qdn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbPi Qb0Y QaNZ QaKi QaM.
Definition Yg5G {F}(start o:state 64 F)msg:=exists en w,
reached Ych en root_open o/\Yy o=Yy w/\
((reached QG.entry_call start Ye1 w/\Ya w(strlit "msg")msg/\reached Ye1 w Ych en) \/
(exists sc e,reached QG.entry_call start YcS sc/\Ya sc(strlit "m")msg/\
reached YcS sc Yhm e/\Ya e(strlit "msg")msg/\Yy e=Yy sc/\
follows_route YYr Yhm e(YqY(strlit "process_message"))w/\
reached(YqY(strlit "process_message"))w Ych en)).
Theorem Yg5H input ctxt s0 k o msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->
(exists te,YgX o msg te) \/Yg5G start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YefA start o msg C Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(YefB _ _ _ _ _ start en process_callers C Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yy o=Yy w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(YeF _ _ _ _ start w ordinary_route_checked C Rw)as(e&Re&Route).
destruct(YefB _ _ _ _ _ start e route_callers C Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(YcSL _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YP _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(Yg5F input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcHG _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(YaE _ _ _ _ Pc);pose proof(YaE _ _ _ _ Steps);
pose proof(YaE _ _ _ _ Pw);pose proof(YaE _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
Qed.
End QbPj.

Module QbPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbPh Qe3 Qdk QaM QaF Qce Qqv QPK QbPj QA4.
Definition Yg5I {F}(start:state 64 F)lower:=forall o msg,
reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->
Yg5G start o msg ->(exists te,YgX o msg te) \/Yg1N o msg.
End QbPk.

Module QbPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qau QA4 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbPf QbPe QaEz QlR Qdk Q8P Qb0O Qh4.
Theorem Yg5J {F}(start prep:state 64 F):
code start=Yi ->reached QG.entry_call start preparation prep ->
exists o ls rt child t msg,
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(Yki _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbE.after_open_site in Ev;inversion Ev;subst.
destruct(Yki _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YPG in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(Yki _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeeh o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN8 YPG=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(Ye9 v Sh)as(child& ->)end.
match goal with E:evaluate(Yfs,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>
exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
Qed.
End QbPl.

Module QbPm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbPh Qe3 Qdk QaM QaF Qce Qqv QPK QbPj QA4 QbPk QbPl.
Theorem Yg5K input ctxt s0 k prep(depth:state 64 HostMemory.HostMemory)lower ev msg te count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yg5I start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yy depth=Yy prep ->
YF depth ev ->Yj depth ev 112=Word msg ->Yj depth msg 8=Word te ->
Yj depth te 152=Word count ->count<>n2w 0 ->Yg1N depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg5J start prep C At)as(o&ls&rt&child&t&m&Ro&Enter&Run& -> &Named).
change(lower<=clock t)in Time;rename Time into T.
change(Yy depth=Yy t)in Same.
destruct(Y1p input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold YF in Active;rewrite G,Ev in Active;injection Active as<-.
pose proof(YWn _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,YgX o m env) \/Yg1N o m).
{ destruct(Yg5H input ctxt s0 k o m(lower+1)D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env&Empty)|Recipient].
- destruct(Yd3U input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)
as(Link&_&_&E&Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold Yj in Message,Env,Count;rewrite M in Message,Env,Count.
unfold Yj in Link,E,Z;rewrite Link in Message;injection Message as<-.
rewrite E in Env;injection Env as<-;rewrite Z in Count;injection Count as<-;contradiction.
- destruct(Yg5E input ctxt s0 k o ls rt t child depth lower m
D U P Ro Enter Run T Same Named Recipient)as(Link&Words).
rewrite Link in Message;injection Message as<-;exact Words.
Qed.
End QbPm.

Module QMD.
Import Base.
Import words.
Import panSem.
Import QY QdA QaR.

Definition YNy {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=
exists from(regions:word 64->N->Prop),Yj s msg 16=Word from/\Yb5 20 regions from/\
Y7 s bs tx msg fence first regions.

Import Qbp Qad Qu1 QZ.
Open Scope N_scope.

Lemma Yg5L {F}(s t:state 64 F)bs tx msg fence first h top:
YNy s bs tx msg fence first ->table_heap_frame s t h top ->
w2n msg+176<=w2n h ->YNy t bs tx msg fence first.
Proof.
intros(sender&regions&Cell&Query&Group)Frame Limit.
pose proof Group as(h0&os&fs&ws&H0&A&_).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
exists sender,regions;split.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite Yq by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(YFz s t bs tx msg fence first h0 top regions Group H0
(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame)
(table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End QMD.

Module QHa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQS Q27 Qtc QgK Qb1 Qar Qez Qcc Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab.
Open Scope N_scope.




Import QeG QPQ QEH QE5 Qjd Qb2s QY Qae.
Definition Yg5M {F}(e:state 64 F)(bs:word 64):=
exists tx key,Ya e(strlit "tx")tx/\Yj e tx 152=panSem.Word key/\
(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).

Lemma Yg5N {F}(e site:state 64 F)msg bs:
YelO site msg(YeoB e) ->
Yg5M e bs ->
YelO site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros(key&Target&Dest&Safe&FromTx)(tx&actual&Named&Cell&Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as<-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.

Import QsI QgE QcW QaA Qmb QY QMD.
Definition YMW {F}(start site:state 64 F)bo arr pl rows n bs c protected:=
exists tx log buf directory floor fence e,
reached QG.entry_call start Yd9 e/\reached Yd9 e YcS site/\Yo e fence/\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)YbA=Some(ValWord buf) /\
w2n buf+64<=w2n tx/\w2n arr+128<=floor/\
YaZ site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yf7 site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\
YfpH site bs pl rows n bo arr tx log buf c directory floor fence/\
(forall msg first,YLW site msg fence first ->YaU site bs tx msg fence first
(YMY(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\Y85 site bs tx fence/\storage_before site tx fence) /\
exists msg first,Ya site(strlit "m")msg/\YLW site msg fence first/\(exists gas,Yj site msg 40=Word gas/\w2n gas<=16777216) /\YNy site bs tx msg fence first/\(Yj site msg 24=Word(n2w 0) ->YgX site msg fence) /\YelO site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).

Lemma Yg5O {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:
YMW start site bo arr pl rows n bs c protected ->Ya site(strlit "m")msg ->
exists gas,Yj site msg 40=Word gas/\w2n gas<=16777216.
Proof.
intros(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&_&m&first&Named&_&Cap&_)Ptr.
unfold Ya in Named,Ptr;rewrite Ptr in Named;injection Named as<-;exact Cap.
Qed.
End QHa.

Module QbPn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qb0T Qbv Qau QmI QZ QaY Qa7 Qpx QJ7 Qi1 QuJ QrA Qfk Qav Qdi Qdn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qaa Qbv QaM QvI Qud QHa QE5 QcW Qjd.
Local Lemma Yg5P(key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.

Theorem Yg5Q {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YcS sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->
YMW start sc bo arr pl rows n bs c protected ->
reached YcS sc Yhm e ->Yy e=Yy sc ->
follows_route YYr Yhm e(YqY(strlit "process_message"))w ->Yy o=Yy w ->
(exists te,YgX o msg te) \/Yg1N o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&_&_&Install&
mv&first&Named&Warm&_&_&Empty&key&Target& (Dest&_) &Safe).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as((top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_) &_).
assert(Reg:Ypq sc msg).
{ apply(Ybdl start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLH start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(YZP sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yo in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rc Entry)).
change(follows_route(YoZ++[seq_first;conditional_no])Yhm e(YqY(strlit "process_message"))w)in Route.
destruct(YGz _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YUP e mid r C Pre)as(_& ->).
pose proof(Yeeu _ _ _ Tail)as ->.
destruct(YLG e mid YdI top fp sp C Ptr Ord Pre)as(New&_&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low&High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized&Gap&Link&Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold Yj;rewrite Mo,Keep,Me;
[exact Link|rewrite Yq by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(Yg5P key Low).
right;exists key,(Yab top(n2w 96));split;[unfold Yo;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold Yj;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
Qed.
End QbPn.

Module QuT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qb0T Qbv Qau QmI QZ QaY Qa7 Qpx QJ7 Qi1 QuJ QrA Qfk Qav Qdi Qdn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qaa Qbv QaM QvI Qud QHa QE5 QcW Qjd.

Import QbPn QbPk QbPj QwM.
Definition Yg5R {F}(start:state 64 F)lower:=forall sc,
reached QG.entry_call start YcS sc ->lower<=clock sc ->
exists bo arr pl rows n bs c protected,YMW start sc bo arr pl rows n bs c protected.
Definition Y9a {F}(start:state 64 F)lower:=forall w msg,
reached QG.entry_call start Ye1 w ->lower<=clock w ->Ya w(strlit "msg")msg ->
(exists te,YgX w msg te) \/Yg1N w msg.
Lemma Yg5S {F}(s t:state 64 F)msg:
Yy t=Yy s ->Yg1N s msg ->Yg1N t msg.
Proof.
intros D(key&hp&H&Msg&Low&High&Slot).
exists key,hp;split;[unfold Yo;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold Yj;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem Yg5T {F}(start:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg5R start lower ->Y9a start lower ->Yg5I start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name(en&w&Path&Same& [Creation|Call]).
pose proof(YaE _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw&Mw&Pw);pose proof(YaE _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia)Mw)as[(te&Empty)|Words].
+left;exists te;unfold YgX,Yj;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+right;exact(Yg5S w o msg Same Words).
- destruct Call as(sc&e&Rc&Mc&Entry&Me&G&Route&Pw).
pose proof(YaE _ _ _ _ Path);pose proof(YaE _ _ _ _ Pw);
pose proof(YMo _ _ _ _ _ Route);pose proof(YaE _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo&arr&pl&rows&n&bs&c&prot&Cat).
exact(Yg5Q start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End QuT.

Module Qer.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNq QRO Qqv Qah Qce QaF Qag Qap QbZ QbM6 QbIM QbIJ QbPd QbI2 QbI3 Qtm QbI8 Qaa QJ Qao Qaf QG QWM QcR QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0.
Open Scope N_scope.
Local Opaque evaluate.

Import QaF6 Qav QxK Q7f QbX QZb QXp QbNq Qda QbZ QWM QNs QNJ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,
YF en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->
Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached YaY en Ycs entry ->Yg1N en msg/\Yfvy entry.
End Qer.

Module QbPo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ Qoa QcH QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles_buf(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a&&ev_stores_avoid_handles_buf se b
|While _ b=>ev_stores_avoid_handles_buf se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b
|Store dst value=>match Yjn dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma Yg5U {F} p(s:state 64 F)q u se:
ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_buf se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YEp _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEW(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEW(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y8m se s _ key Shape);intros x Apart.
rewrite Ygt by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YEp se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma Yg5V {F} root(start s:state 64 F)se p:
ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_buf se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg5U a u b t se' Ok Exact Edge).
Qed.

Theorem Yg5W {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_handles_buf se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yjn dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(Yg5V root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydj3 se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_buf:
forallb(fun item=>negb(YZI(fst item)) ||
ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YZI].
Local Lemma Yg5X {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YZI f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _
(QoO.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import QCc Q5Q.
Theorem Yg5Y {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YH ev ->(off=24 \/off=32 \/off=40) ->
Yjn e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YB8 caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YdAg u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YM2 body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(Yg5W body(set_locals ls(dec_clock caller))u(params f)e value offset v
(Yg5X caller f args body ls rt Code(YeSl f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YP body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeSm caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(Yg5W b(set_locals als(dec_clock s))u(params g)e value offset v
(Yg5X s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdJI;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbPo.

Module Qpo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRb QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

Import QayA QCc QZ.
 
Import QLR QbPo.

 
Definition Yg5Z(ev a:word 64) :=
YeTB ev a \/(exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).

Theorem Yg5a {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YH ev ->Yg5Z ev a ->
Yjn e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeTC caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact(Yg5Y caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem Yg5b {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yjn dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YN site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->Yn6 a s pc ls0) ->
Yn6 a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeSj summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YeSn caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yjn e)as[offset|]eqn:Place.
*exact(Yg5a caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(YjR _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YXF.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import Qvq QDt Qxu QayB Qm6 QdW Qe8 Qd9 Qap Qbu QbX QmZ SiteEm QJ QN QT.

Import QGI.
Local Example buffer_read_quiet:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Yg5c {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->Yyu f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
Yn6 a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeTE s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold Yyu in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeSz s t f args body ls rt r Code Heap Entry Run a).
- apply(YFi s f args body ls rt a Code Entry).
exact(YeT9 s f args body ls rt scratchStart rs
(Yri _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yri in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkE s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkF s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdkH s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeT0 s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvQ in Eq
by(destruct Record as(_&Room&_);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qpo.

Module QbPp.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QgC QvP QYD Qxu QiA QBe QH4 Qos QqO QCc QGI QHn Qvq Qap QG QJ Qao Qaf QN QT QQ.

Open Scope N_scope.
Local Opaque evaluate.

Import QbAz Qpo.
Local Example batch1_call_check_bf:
forallb(fun r=>YRs isW1
(QgC.bodyof r)(rootS r)Yyu)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_bf:
YRs isW3
(QgC.bodyof b2R)b2S Yyu=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Yg5d r:In r closed ->YoO r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem Yg5e input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg5d r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg5b isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y8O isW1 wreq1 spT _[]scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(YdzI r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdzH r Batch)).
- exact(YdzJ r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en
(rootS r)Yyu b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YdzK r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg5c s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem Yg5f input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site b2R args ->
QJ.entry_call caller b2R args(QgC.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
Yn6 a caller(QgC.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YoO b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller b2R args
(QgC.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg5b isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(QgC.bodyof b2R)en
[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfGC).
- exact(YfGD scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW3(QgC.bodyof b2R)en
b2S Yyu b be p s f actual(proj1 Map)
batch4_call_check_bf At Called Summary)as Standard.
pose proof(YB8 caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGE scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg5c s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbPp.

Module QbPq.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QzC QgC Qxu QiA QH4 Qos QqO QCc QGI QHn Qvq Qap QbB0 QvN Qci Qax Qaa Qe8 QdW QG QJ Qao Qaf QN QT QQ QaO Qnf QbX QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QbB1 Qpo QbPp.
Local Definition Yg5g f:=memb f(strlit "divmnu"::dvC).
Local Definition Yg5h(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:
forallb(YaG Yg5h Yg5g)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition Yg5i f:=Yyu f||
bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:
forallb(fun r=>YRs isW1(QgC.bodyof r)(rootS r)
Yg5i)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Yg5j r:In r closed2 ->YoO r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem Yg5k input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg5j r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg5b isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y8O isW1 wreq1 spT _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydzg r Batch)).
- exact(Ydzi r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en(rootS r)
Yg5i b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg5i in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Ydzj r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg5c s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YFi s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yjn de)as[offset|]eqn:Place.
-- assert(Descendant:reached(QgC.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(Yg5a caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YXF.
pose proof(Ye03 r scratchStart en Batch(proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site Yg5h Yg5g bd=true).
{ exact(Yeq _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcF s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(YiB a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(YiB a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfGN input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(YiB a(memory s a))Fits Own).
Qed.
End QbPq.

Module QbPr.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QvP QgC Qxu QiA QH4 Qos QqO ShaEffect RmdEffect QzL QzV QIo Qe8 QdW QCc QFV QGI QHn Qvq Qap Qnf QG QJ Qao Qaf QN QT QQ Qae Qad QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QbAy Qpo QbPp QbPq.
Local Definition Yg5l:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:
forallb(fun f=>Yyu f||memb f Yg5l)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_bf:
forallb(fun r=>forallb(fun f=>YeTF isW3
(QgC.bodyof r)(rootS3 r)f(fun _=>false))Yg5l)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma Yg5m f:isW3 f=true ->
Yyu f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f Yg5l.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yri in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yri;exact Other.
- apply Yri in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma Yg5n r:In r closed3 ->YoO r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Yg5o input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg5n r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg5b isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y8O isW3 wreq3 spT3 _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YeSH r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeSJ r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(Yg5m f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeSK r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg5c s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcF s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeTm r scratchStart en Batch(proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcF s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeTn r scratchStart en Batch(proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(YeTH isW3(QgC.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbPr.

Module QbPs.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q79 QgC QvP Qxu QiA QDH QbB5 Qos QCc QFV QGI QHn Qm6 Qvq Qap QG QJ Qao Qaf QN QT Qaa QQ QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Q96 Qpo QbPp QbPq QbPr.
Local Definition Yg5p f:=Yyu f||
bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:
forallb(fun r=>YRs isWB
(QgC.bodyof r)nSB Yg5p)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Yg5q r:In r closed5 ->YoO r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma Yg5r {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition Yg5s {F}(s:state 64 F)args body ls rt a:Prop:=
code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
Yn6 a s body ls.

Theorem Yg5t input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(QgC.bodyof r)en p s ->
YN p(strlit "fq12_inv")actual ->Yg5s s actual body als art a) ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(Yg5q r Batch)as Name.
assert(Mark:YLI site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfH1 input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(QgC.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(Yg5b isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(QgC.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap
(YfGF r Batch)Room(okH5 _ _)(sok5 _)(YfGG)).
- exact(YfGH r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isWB(QgC.bodyof r)en nSB
Yg5p b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg5p in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGI r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(Yg5c s f _ bd als art ev a rs Cs Standard
(Yg5r s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfH2 input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfGI r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydh s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbPs.

Module QbPt.
Import QLR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QA8 QFd QgC QvP QiA QEc LinRel QCc QFV QGI QHn Qm6 Qvq Qap QDt QdW Qe8 QqB QH4 Qwz QAO QJ Qao Qaf QN QT QG QQ QmZ SiteEm Qos QU QqO.

Open Scope N_scope.
Local Opaque evaluate.

Import QxC Qpo QbPp QbPq QbPr QbPs.
Local Definition Yg5u f:=YeSw f||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:
YRs isWR(QgC.bodyof mR)rS Yg5u=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_bf:YoO mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_bf:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma Yg5v {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma Yg5w {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YSa scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(Yg5v _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(Yg5v _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeSa vs j 1%Z[]len AtL),YeSZ in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma Yg5x {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma Yg5y {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YOK _ _ Shape).
Qed.

Local Lemma Yg5z {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(Yg5x _ _ _ Args).
exact(Yg5y s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma Yg60 {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg5z s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydh s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)
as(len&_&EvalL&Count).
pose proof(Yg5w s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbeK(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.

Local Lemma Yg61 {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg5z s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydh s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)
as(len&_&EvalL&Length).
pose proof(Yg5w s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
refine(YcNt(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.

Local Lemma Yg62 {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg5z s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)
as(dst& -> &EvalD&Dst).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)
as(n&_&EvalL&Size).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)
as(total&_&_&Length).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)
as(off&_&_&Offset).
pose proof(Yg5w s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet_bf Enter Run Flow)as(ret& ->).
pose proof scratch_word_bf as Narrow.
destruct(YbVG(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition Yg63(vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition Yg64 {F}(a:word 64):Prop:=
forall(s:state 64 F)args vs body ls rt,
code s=Yi ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
Yg63 vs scratchStart ->
Yn6 a s body ls.

Theorem Yg65 input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site mR args ->
QJ.entry_call caller mR args(QgC.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
@Yg64 HostMemory.HostMemory a ->
Yn6 a caller(QgC.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_bf Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(Yg5b isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(QgC.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeSW)
retsR_sound rrelR_sound).
- exact(YeSX scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ en Code _ _ AtSite)as Cs.
pose proof(YSC isWR(QgC.bodyof mR)en rS
Yg5u b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeSY scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold Yg5u in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeSz s out f actual bd als art r Cs Heap Enter Run a).
+apply Yri in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YB8 caller mR args _ ls rt ev Code modular_portable_bf Entry Active
_ _ AtSite)as Current.
exact(Yg5c s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(Yg62 s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*exact(Yg60 s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*exact(Yg61 s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(Yg5y s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(YeSb scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbPt.

Module QqQ.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA Qci QaO QaU QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt.
Local Definition Yg66:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:
forallb(fun f=>memb f Yg66)YeQh=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Yg67 f:YoO f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YoO;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yri _ _(proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold Yg66 in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_bf:YmA(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma Yg68 input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem Yg69 input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args Yg8 ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
Yg5Z ev a ->
let en:=set_locals ls(dec_clock caller)in
@Yg64 HostMemory.HostMemory a ->
evaluate(Yg8,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(Yg68 input ctxt initial k Decls)as C0.
pose proof(YP _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yg8 en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)
as Preserve.
pose proof(YfGB en t r(YiB a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 active_writer_table)Yg8 en
p s Code Preserve At));exact Active. }
pose proof(YP Yg8 en Code p s At)as Cs.
pose proof(Qci.entry_body s f actual bd als art Cs Enter)as ->.
destruct(Yg67 f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(Yg5e input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(Yg5k input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yg5o input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yg5f input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(Yg5t input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfHt input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yg65 input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qns QZ.
 
End QqQ.

Module QbPu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbSa f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:YeR(Ylx YbSa)dispatch_cell_callee Ykh=true.
Proof. vm_compute;reflexivity. Qed.
Import QLR Qpo QqQ.
Theorem Yg6A input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)Ykh mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->
scratchStart<=w2n a ->Yg5Z ev a ->
evaluate(Ykh,mid)=(r,last) ->YaW r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:YdW Ykh mid P Ykh).
{ refine(Yyl _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf5 _ YbSc p Q s t rr(YP _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YP _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSc _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yg8,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yg8 ls rt)by(exists vs;auto).
split.
*pose proof(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:YmA(strlit "run_precompile")=true))as B.
rewrite(Yap _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(Yg69 input ctxt initial k p s args ls rt ev a rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y1m a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End QbPu.

Module Qq5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qak Qj3 QY Q81.
Local Opaque guestAst.
Import QLR Qpo QbPu.
Theorem Yg6B input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->
scratchStart<=w2n a ->Yg5Z ev a ->
Yj en ev 112=panSem.Word msg ->Yiw en msg ->
evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd9w en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YWs en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Yba(strlit "ev")112)(Seq YuK Ykh):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuK Ykh)(YCK en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Ykh mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(Yg6A input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qq5.

Module Qx9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QLn QxX QCi QU3 Qc4 Qep Qak QaX Qb4 QaJ Qbe Qbm QQT Qj8 QU QT QN.
Open Scope N_scope.
Definition Yg6C x:=negb(x=?86) &&negb(x=?87) &&
negb(existsb(N.eqb x)YfUX) &&negb(x=?81).
Definition Yg6D:=List.filter Yg6C YfUm.
Example funded_residual_bytes_checked:Yg6D=
[32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold Yg6D;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.

Definition Yg6E {F}(s:state 64 F):=exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
List.In(w2n b)Yg6D.

Local Lemma Yg6F(test bank:N->bool)x:
x<256 ->bank x=false ->test x=true ->
List.In x(List.filter test(List.map N.of_nat
(List.filter(fun i=>negb(bank(N.of_nat i)))Yzz))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.

Lemma Yg6G {F}(s t:state 64 F)j:after_mload_cases s t j ->
YbS s t j \/Yg6E s.
Proof.
intros([Clean|([Clean|(pc&b&Pc&Fetch&Bad&J&Ji)] &NoAr)] & [Clean0|NoLoad]);
try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(Yg6F Yg6C YpZ(w2n b)_ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))YfUX=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold Yg6C;now rewrite J,Ji,A,L.
Qed.
End Qx9.

Module QrL.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QZ QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QeC.

Import QNg QmD.

Open Scope N_scope.

 
Theorem Yg6H input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall s t ev,reached QG.entry_call start preparation s ->YF s ev ->lower<=clock t ->
evaluate(preparation,s)=(None,t) ->YfBO s t ev) ->
(forall s t ev,reached QG.entry_call start Ycg s ->YF s ev ->lower+1<=clock t ->
evaluate(Qb7.start_call,s)=(None,t) ->YfBO s t ev) ->
forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y3Q head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YcMA _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
destruct(YbdX start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(YbdY start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ydh6 input ctxt s0 k lower s D U P Site ltac:(lia))
as(child&r&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Bank).
pose proof(YMw s post(YP _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybj _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key[->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(Yap _ _(proj1 active_writer_table)(Qb7.start_call,x)(YP _ _(proj1 M)_ _ Xt)eq_refl _ _ Call).
- exact(Yap _ _(proj2 active_writer_table)(Qb7.start_call,x)(YP _ _(proj1 M)_ _ Xt)eq_refl _ _ Call). }
unfold YF in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as<-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbH _ _ _ _ _ _(Ydx z _ r 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Fields:YfBO s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold YF;rewrite KeysX by auto;exact Ev)ltac:(lia)Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia)Run a A)|].
pose proof(proj2(Yevd child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite Yq in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(Ye0I start head(proj1 M)At)as(r0&R0&fp&top&Fp&Top&Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as<-.
pose proof(Yn _ _ _ _ _ _ At(Yck head _(prefix_entry head)))as Loop.
destruct(Ymq start _ Yca(lower+1)M(Yae _ _ _ D)U P eq_refl Loop Time)
as(h&f&sp& (_&Fp' &_) &_&_&Floor&_);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as<-.
split.
- apply(YfBL s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b&cap&top0&B&C&_&_&Side).
exists b,cap,top;assert(W:forall i,List.In i[8;16;232] ->Yj head child i=Yj s child i)
by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.

 



Import Q0x QdK QbM QlN Q6b Qd8 Qiy QqT Qd3.

 
End QrL.

Module Qwo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA Qxv QmU Qew QnX QZb Q2z QbPT QbPU Qcy QAu QbPV QwL QkA QkN QbPS Qis QjC QjJ QG Qnh QjS QsH QeA Qb5 Qcn Qau Qaj QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YVt.
Import Relations.Relation_Operators.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL.
Definition Yg6I {F}(x y:state 64 F):=
Yao Yar x=true/\ evaluate(YV,dec_clock x)=(None,y).
Definition Yg6J {F}(start target:state 64 F):=
exists head before after,reached QG.entry_call start driver head/\QbB.driver_prefix head before/\
Yg6I before after/\Yao Yar after=true/\
31<=YfNz before/\YfNz after<31/\
clos_refl_trans _ Yg6I after target.








Definition Yg6K {F} root(start:state 64 F)credit:=forall s t b price n,
let e:=opcode_returned b price in
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->YsU(dec_clock s)t e ->
YayR e ->Yft s n ->2^64<=n<=credit ->Yg4M s t ->
(exists ev,YF s ev/\w2n(Yaa(memory s)ev 64)=18446744073709551615) ->
Yg4O s b ->Yg6J start s ->exists m,Yft t m/\m<n.
End Qwo.

Module QbPv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbIP QaR Qax6 QdF Qgj Qc6 QdK QZL QJ Qao Qaf QG Qf8 QaA Qbd QaW QaQ QU QaH QY.
Open Scope N_scope.

Definition Yg6L {F}(start:state 64 F):=forall en site s xs b ls rt,
reached QG.entry_call start YaI en ->reached YaI en site s ->
YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
let call:=set_locals ls(dec_clock s)in exists bs tx msg fence first owns,
Y7 call bs tx msg fence first owns/\
(forall ev tab key,YDA call warm_addresses ev tab key ->Yan call msg 152 tab).

Theorem Yg6M {F}(start:state 64 F):
Yg6L start ->YfBs start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs&tx&msg&fence&first&owns&Tables&Address).
set(call:=set_locals ls(dec_clock s))in*.
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_).
assert(Slot:YeLq call bs tx msg tab).
{ destruct field.
- destruct At as(G&Dom&Slot&_);rewrite B in G;injection G as<-.
exists bs,(block_rows++[YaF]),YaF;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(Yfke call bs tx msg fence first owns tab Tables Slot)as(top&r&Ptr&Fit&Id&Ready&_).
exists top,r;auto.
Qed.
End QbPv.

Module QbPw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe3 QXp Q0x QWM QdK Qap QAu QG QQ QT QN QJ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai QaL Qdk QbX Qag Qaf Qqv QNs QNJ Qah Qce QVo QCi Qab QZ QcR QbPd QZb.
Open Scope N_scope.
Import QnX QbPd QaAB QbK QPK QaF QA4 QCW Qe3 QaF6 Qav Qaz Qap QRO QiW QbF QbZ Qjy QdQ.
Example opening_arena_check:arena_check(Yqa YbQm(strlit "frame_new"))Yfs=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation prep ->lower<=clock prep ->Yy en=Yy prep ->Y8 en.
Proof.
intros M B U P Site Time Same.
destruct(Yd9A start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWn op z ret Run)as Tick.
pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YvZ _(YaD9 YbQm(strlit "frame_new")YbQn)
Yfs opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaL;rewrite(f_equal snd Same:globals en=globals prep).
change(YaL(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End QbPw.

Module QoF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe3 QXp Q0x QWM QdK Qap QAu QG QQ QT QN QJ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai QaL Qdk QbX Qag Qaf Qqv QNs QNJ Qah Qce QVo QCi Qab QZ QcR QbPd QZb.
Open Scope N_scope.
Import QnX QbPd QaAB QbK QPK QaF QA4 QCW Qe3 QaF6 Qav Qaz Qap QRO QiW QbF QbZ Qjy QdQ.
Example opening_arena_check:arena_check(Yqa YbQm(strlit "frame_new"))Yfs=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation prep ->lower<=clock prep ->Yy en=Yy prep ->Y8 en.
Proof.
intros M B U P Site Time Same.
destruct(Yd9A start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWn op z ret Run)as Tick.
pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YvZ _(YaD9 YbQm(strlit "frame_new")YbQn)
Yfs opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaL;rewrite(f_equal snd Same:globals en=globals prep).
change(YaL(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.

Import Qer.
End QoF.

Module Q5g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QU Qim Qay QbJ QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r.
Import panSem.
Import Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH QyY QzN QAr.
Import SourceSemantics.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU QQ Qav Qae QV7.
Import extra.
Import finite_map alist.
Import QJ Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import Qmr Qcz Qae0 Q0f QaJ Qiq.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Yg6N(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release")
|_=>false end.
 
Definition Yg6O:=outside_names(map strlit["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++QVA.YCh).
Example fp_family_table:forallb(YaG Yg6N Yg6O)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site Yg6N Yg6O YA=true.
Proof. vm_compute;reflexivity. Qed.

 
Definition alloc_site(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "frame_mem_alloc")
|_=>false end.
Example alloc_site_checks:
forallb(YaG alloc_site YlV)(functions guestAst)=true/\
forallb(YaG alloc_site Yje)(functions guestAst)=true/\
excludes_site alloc_site Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yg6P {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YD QG.entry_call s lower ->YC QG.entry_call s lower ->
alloc_site p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
destruct alloc_site_checks as(A&B&C).
apply(YkR alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.

Definition Y9o(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma Yg6Q floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->Y9o floor g ->Y9o floor h.
Proof. intros E(fp&Fp&L);exists fp;rewrite E;auto. Qed.
Lemma Yg6R floor g h:(forall k,List.In k YIe ->FLOOKUP h k=FLOOKUP g k) ->Y9o floor g ->Y9o floor h.
Proof. intros Eq;apply Yg6Q,Eq;right;left;reflexivity. Qed.

Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site Yg6N Yg6O root=true.
Hypothesis RootSafe:Yqc root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s.
Lemma Yg6S(s:state 64 F)p f args:reached root en p s ->YN p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(YaT Yg6N Yg6O fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Yg6N]in Good;
rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma Yg6T p s q u:reached root en p s ->YbLL p s q u ->YXm(Y9o floor)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YP _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLM in Ex;rewrite D in Ex;pose proof(Yb2K _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Yg6Q floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YazA in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")YIe)by(right;left;reflexivity).
exact(Yaz8 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(Yg6S s p _ args Site Here(or_introl eq_refl)).
- apply(Yg6Q floor(globals s));[|exact Ord].
refine(YvW _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Yg6Q floor(globals s));[|exact Ord].
refine(YvW _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yd1 _ _ _ _ _ _ _ _ YzF Look)as(n&_&N& ->).
destruct(YyT n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
apply(Yg6Q floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(Yd1 _ _ _ _ _ _ _ _ Qay.release_lookup Look)as(w& -> &W& ->).
destruct(YaCu _ _ _ s t w v Look Run)as(G&_).
apply(Yg6Q floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) & (O1&O2&O3&O4&O5&_)).
destruct(YdIE(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_&_&G&Le&_).
destruct Ord as(fp0&F0&L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as<-.
exists(Yab fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(Yg6S s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma Yg6U x:reached root en(fst x)(snd x) ->Yqc(fst x) ->YXm(Y9o floor)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLB YIe(Y9o floor)_ lower p s(YP _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Yg6R;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(YbLO p s q u Edge(YP _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YL9 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(Yg6T _ _ _ _ Site Writer).
Qed.
Theorem Yg6V r t:evaluate(root,en)=(r,t) ->Y7e r ->lower<=clock t ->Y9o floor(globals en) ->Y9o floor(globals t).
Proof. intros Run Ok Low Init;exact(Yg6U(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.

Example dispatch_directly_safe:Yqc YA.
Proof. intros k In;vm_compute;reflexivity. Qed.

 
Theorem Yg6W {F}(en t:state 64 F)floor lower r:
code en=Yi ->
(forall p s args,reached YA en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s) ->
evaluate(YA,en)=(r,t) ->Y7e r ->lower<=clock t ->Y9o floor(globals en) ->Y9o floor(globals t).
Proof.
intros C Ar;exact(Yg6V YA en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End Q5g.

Module QbPx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.
Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QdB QJN QVw QBo Q9Z QUy QhB Qc4 QvX Qd1 QcK Qe2 Qbq Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB.

Import QpC Qgl Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qaj Qgp QiT QnE QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU.

Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 QDx Qpm QRR Qak QGt Q2u Q2I Qae QVk QcO Qai Qao Qav Qcm QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Q2p QCi QN3 QbM QVo Qr7 QaM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r.

Import QdK Q0x QkA QkN QLn QmD Qxv QbP Qcy Qaj Qau QgA QCi QbT Qh9 QbDl QUf QVo.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU Qgw QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import Qae QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq QaJ Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav.

Import QoI Q5g Qps Qcz QcO Qjo.

Open Scope N_scope.
Local Opaque evaluate.

Lemma Yg6X {F}(start s:state 64 F):YbR start s ->YbR start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
destruct(YUV start s(dec_clock s)root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.

 




Import QGt.
 
End QbPx.

Module QbPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.
Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QdB QJN QVw QBo Q9Z QUy QhB Qc4 QvX Qd1 QcK Qe2 Qbq Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB.

Import QpC Qgl Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qaj Qgp QiT QnE QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU.

Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 QDx Qpm QRR Qak QGt Q2u Q2I Qae QVk QcO Qai Qao Qav Qcm QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Q2p QCi QN3 QbM QVo Qr7 QaM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r.

Import QdK Q0x QkA QkN QLn QmD Qxv QbP Qcy Qaj Qau QgA QCi QbT Qh9 QbDl QUf QVo.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU Qgw QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import Qae QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq QaJ Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qps Qcz QcO Qjo QGt QkN QSN QtZ Qj8 QSk QKI QxX QIi QwH QnH QLn QTL QN3 QbM QCi QU3 Qlx QE0 QDe QP7 Qff Qbz QcA.
Import Base.
Import QkN QdK QmD QG Qai Qxv Qaj Qau QQ QT QN QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QN4 QCs Qym QtZ Qkw QqE QJg Qtn.

Import QbPx QxX QLn QCi QU3 QCZ QAu QVo Qj8.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma Yg6Y {F}(start s t:state 64 F):
YbR start s ->evaluate(YV,s)=(None,t) ->
(forall ev rec,Yay s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Ydw s t ev rec) ->
(forall ev,YF t ev ->Yad t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
YbR start t.
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Run Obs BufT Mono.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Obs ev rec Live Fr Gap)as(Next&Keep).
destruct(YUV start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfFu s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(Yg11 s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.

Lemma Yg6Z {F}(s t:state 64 F)j:YbS s t j ->Yq5 s t j.
Proof. intro C;unfold Yq5,YfVU,YfVT,QU3.after_mload_cases,YfUZ;repeat split;left;exact C. Qed.

 
Theorem Yg6a input ctxt s0 k x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV(dec_clock x) ->mapped(dec_clock x) ->
YbR start(dec_clock x) ->Y8(dec_clock x) ->
evaluate(YV,dec_clock x)=(None,y) ->source_work YI YV(dec_clock x)=Some j ->
(forall ev,YF y ev ->Yad y ev) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
YfFp(dec_clock x)y j ->
(Yq5(dec_clock x)y j ->YbR start y) ->
YbR start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in*.
assert(T:(forall ev rec,Yay s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Ydw s y ev rec) ->YbR start y)
by(intros O;exact(Yg6Y start s y Bh Run O P1 P2)).
destruct(classic(YfLf s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(YfLg s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbS s y j))as[Cl|NC];[exact(Res(Yg6Z s y j Cl))|].
destruct(classic(YfUY s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(YfUa input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:YfUZ s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YfUc s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(YfUd s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~YfUb s).
{ intro MF;apply NPM;apply(YfVL s);[|exact MF].
exact(YdeM(dec_clock s)s eq_refl(proj2(Yg16 start s Bh))). }
destruct(classic(YfVS s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(YfVR false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(Y7R true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(YfVR true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(Yg44 s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(Yg45 s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.

 



Import QnY.
 
End QbPy.

Module BBPc.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU Qgw QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import Qae QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq QaJ Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 QCs Qym QtZ Qkw QqE QJg Qtn QbPx QxX QLn QCi QU3 QCZ QAu QVo Qj8.


Import QbPy Qps QnY.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem Yg6b {F} root(start s t:state 64 F):
panSem.code s=Yi ->reached root start YV s ->evaluate(YV,s)=(None,t) ->
(exists mid fin,reached root start Ybv mid/\evaluate(YfU,Ya5 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybv,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,let call:=Ybm(Ya5 s)pc in eval s(Yba(strlit "ev")0)=Some pc/\reached root start YA call/\
evaluate(YA,call)=(None,u) /\t=YjJ s u pc).
Proof.
intros C At E;destruct(YbMQ _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya4 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YfU(Ya5 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMR _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaN YI YA(Ybm(Ya5 s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)u n C Call N);
unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaN YI Ybv last)as(j&J);destruct(YahR _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Pc|auto].
Qed.

Theorem Yg6c input ctxt s0 k lower head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->~Yq5(dec_clock x)y j ->
~(YdeL a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YFN a ->YFN u) ->
(Yq5(dec_clock x)y j ->YbR start y) ->
YbR start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(Yq5(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~YbS(dec_clock x)y j)by(intro C;exact(NAS(Yg6Z _ _ _ C))).
destruct(Yg6b _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,YF y ev ->Yad y ev).
{ assert(Live:YFN(dec_clock x))by exact(proj2(Yg16 start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:YFN y).
{ subst y;set(a:=Ybm(Ya5(dec_clock x))pc)in*.
pose proof(YdeM(dec_clock x)a eq_refl Live)as La.
destruct(YRK a u Body)as(op&Fetch);apply(YdeM u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(YdeL a op))as[C|Bad];[exact(YdeN a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdeJ a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
exact(YdeV(w2n op)(Ya0 a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(YM9 a _ ev rec eq_refl Stack)Call Flow).
- exact(YdeS(w2n op)(Ya0 a(w2w op))z ev rec r Sw eq_refl Ma Fr(YM9 a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' &rec' &_&_& (Sy&Bf)).
unfold YF in Ev;pose proof(proj1 Sy)as Ev';unfold YF in Ev';rewrite Ev in Ev';injection Ev' as<-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Y9o(w2n fp)(globals(Ybm(Ya5(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybm(Ya5(dec_clock x))pc)p s ->
YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6P start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6W _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Yg15 start(dec_clock x)y j Mi(Yg6X start x Bx)Arena Run W P1 P2
(fun Un=>Yg6a input ctxt s0 k x y j D Inside Mi(Yg6X start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.

 
Definition Yg6d {F}(start:state 64 F)lower:=
(forall head x y j pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->~Yq5(dec_clock x)y j ->
~(YdeL a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YFN a ->YFN u) /\
(forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yq5(dec_clock x)y j ->YbR start y).

Theorem Yg6e input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg6d start lower ->Yg18 start lower.
Proof.
intros D start U P(OtherB&Short)head x y j At Past On Run Next Cut Bx W.
exact(Yg6c input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W
(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.

Module QrY.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.


Import BBPc QAt Qzm Qtn Qj8.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma Yg6f(op:word 8):YpZ(w2n op)=true ->
~(Yws YcH 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold YpZ in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold YdDO in Old;apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up;right;right;lia.
+unfold YdCe in Placed;apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B;right;left;lia.
*left;exact Static.
Qed.

 
Lemma Yg6g {F}(s y:state 64 F)j pc(op:word 8):
eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w op)) ->~Yq5 s y j ->
~(YdeL(Ybm(Ya5 s)pc)op \/95<=w2n op<=127 \/144<=w2n op<=159) ->
(w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/YfUY s \/YfUb s \/
YfVS s \/Y7R true s \/Yg44 s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(YfUY s))as[A|NA];[right;right;left;exact A|].
destruct(classic(YfUb s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(YfVS s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(Y7R true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(Yg44 s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~YfLf s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(YpZ(w2n op))eqn:E.
- left;apply(Yg6f op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.

Import QUf QCi Qcz QcO.

 
Definition Yg6h {F}(start:state 64 F)lower(C:state 64 F->word 8->Prop):=
forall head x y j pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->~Yq5(dec_clock x)y j ->
C(dec_clock x)op ->YFN a ->YFN u.

Definition Yg6i {F}(start:state 64 F)lower:=
Yg6h start lower(fun _ op=>w2n op=231 \/w2n op=232) /\Yg6h start lower(fun _ op=>w2n op=86 \/w2n op=87) /\
Yg6h start lower(fun s _=>YfUY s) /\Yg6h start lower(fun s _=>YfVS s) /\
Yg6h start lower(fun s _=>Y7R true s) /\Yg6h start lower(fun s _=>Yg44 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yq5(dec_clock x)y j ->YbR start y).

 
Theorem Yg6j input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg6i start lower ->Yg6d start lower.
Proof.
intros D start U P(Ext&Jmp&Ari&Byt&Wid&Sho&Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(Yg6g(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfVK a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.

 
End QrY.

Module QbPz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qoy Qj8 QXx Qbg Qde QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.
Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QtZ Q6j QdH QQC QSo Qcg Qmw QdX QwY Qqm QUU QU7 QSy QVb QSp Qro QAC QA5 Qi8 Qjv Qqi Qba Qd9 Qbn QPs Qqx QtM QpU QBl Qad4 QGi Qgl QwG Q5f QRN QfN QiP Qkm QN2 QsJ QbP QEo Qoy QdB Qkf QDa QGK QbCN QSN QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.


Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QlJ QbM Qcg QgF Qpm Qd8 QDx QGt QtZ QUf.

 
Lemma Yg6k {F} stmt(s:state 64 F)ev rec:mapped s ->YH ev ->
forall site f args,YcH f=true ->YN site f args ->YcE stmt s(fun x=>YiG x ev rec)site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>YiG x ev rec).
intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YdAI ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YA3 f Check))as K.
exact(Ybx key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybh z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Ygq z ev ->Yad z ev ->P z)by(intros St Buf;split;[unfold Ya3;tauto|exact Buf]).
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(YdAc x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Yddj x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Yddk(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yen x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YCU x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Yddl(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yen x _ ev eq_refl Gx)).
Qed.

 
Theorem Yg6l {F} conditional(s t:state 64 F)ev rec r:
mapped s ->YH ev ->YiG s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaW r ->YiG t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>YiG x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(Ysm x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:YdW(jump_body conditional)s P(jump_body conditional)).
{ refine(YdDT(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev&Cur&Empty&St) &Buf).
assert(A:eval x(Yfn(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(Ydx x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YLh _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
*split;[unfold YF in*;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh in*;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
*apply(YiL x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold YmJ in I;lia|exact Buf].
+intros x res y At L E Good;exact(Ysl q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(Ysm x z ev rec Eq L).
+exact(YoW(jump_body conditional)s P T YcH(Yg6k(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

 
Theorem Yg6m {F} conditional(s t:state 64 F):
mapped s ->eval s Yaq=Some(ValWord(n2w(YFl conditional))) ->
evaluate(YA,s)=(None,t) ->YFN s ->YFN t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdeJ s t ev rec(n2w(YFl conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=Ya0 s(n2w(YFl conditional)));intros z r Run Good.
destruct(Ye3j conditional)as(Route&Look).
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r Route Look eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Yg6l conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);
destruct o as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QbPz.

Module BBJump.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.


Import QrY QbPz QtZ.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yg6n {F}(start:state 64 F)lower:=
Yg6h start lower(fun _ op=>w2n op=231 \/w2n op=232) /\
Yg6h start lower(fun s _=>YfUY s) /\Yg6h start lower(fun s _=>YfVS s) /\
Yg6h start lower(fun s _=>Y7R true s) /\Yg6h start lower(fun s _=>Yg44 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yq5(dec_clock x)y j ->YbR start y).

Theorem residuals5_of_6 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg6n start lower ->Yg6i start lower.
Proof.
intros D start U P(Ext&Ari&Byt&Wid&Sho&Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(Yg6m false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg6m true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

 
End BBJump.

Module QbQ0.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym QtZ Qkw QqE QJg Qtn Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.

Import Qkw QqE Qa1 Qad8 QajJ QQ8 QGt Q9F QaZ Qbf Qad6 QdX QDx Qpm Qd8 QbM Qj7 Qd4 Qcg Qac Qag QQ QG Qbg Qaf QT QN Qap QZ QY QbF QaF QdL Qbq QaU QeF Qe2 Qeo Qb4 QU Qam QJ Qsg Qaql Qaqo Qaqn Qaqu Qaqq Qaqt Qaqs Qaqr Qaqp Qaqm Q5L QII Qbm Qfa QaJ QGQ Qacq Qdy Qak QiV QaD Qc0 Qao QFt QbD Qaqw Qbn.
Import extra.
Import QQ QG QaU Qag Qaqy Q6j QVC QMU Qcg Qoy Qgw Qym.

Import Qj8 QajJ Q2u Qpm Qd8 QDx QGt QbAA QCs QtZ Qaql.

 
Lemma Yg6o {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YiG s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
YiG t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YM9 u(set_locals(locals s)u)ev rec eq_refl).
exact(YdeP en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(YM9 s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

 
Theorem Yg6p {F} exchange(s t:state 64 F):
mapped s ->eval s Yaq=Some(ValWord(n2w(YKz exchange))) ->
evaluate(YA,s)=(None,t) ->YFN s ->YFN t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdeJ s t ev rec(n2w(YKz exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=Ya0 s(n2w(YKz exchange)));intros z r Run Good.
destruct(Ye3q exchange)as(Route&Look).
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r Route Look eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->YiG x ev rec ->evaluate(Ye2h a b,x)=(r0,u) ->YaW r0 ->YiG u ev rec)
by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(Yg6o x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,Yef(effect_function YcH fuel)stmt=true ->mapped x ->YH ev ->
YiG x ev rec ->evaluate(stmt,x)=(r0,u) ->YaW r0 ->YiG u ev rec)
by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(Ysl stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,YiG x ev rec ->Ya3 x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,Yy u=Yy x ->memaddrs u=memaddrs x ->YiG x ev rec ->YiG u ev rec)
by(intros x u E _;exact(Ysm x u ev rec E)).
assert(Le:YiG(set_locals FEMPTY(dec_clock en))ev rec)by exact(YM9 s _ ev rec eq_refl L).
destruct exchange.
- exact(YfB8 ev rec(fun x=>YiG x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(YfB7 ev rec(fun x=>YiG x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End QbQ0.

Module BBSwap.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz QtZ.

Import BBJump QbQ0 QCs.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yg6q {F}(start:state 64 F)lower:=
Yg6h start lower(fun s _=>YfUY s) /\Yg6h start lower(fun s _=>YfVS s) /\
Yg6h start lower(fun s _=>Y7R true s) /\Yg6h start lower(fun s _=>Yg44 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yq5(dec_clock x)y j ->YbR start y).

Theorem residuals6_of_7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg6q start lower ->Yg6n start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(Yg6p false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg6p true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

 
End BBSwap.

Module QbQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.
Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn QtZ Q6j QIi Qiu QwH QbCW Qu5 QDS QKI QbCj Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCO QCY Qgn Qba QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QbCN QaX Qgw QtM Qqx QgA QLg Qj8 QdP QadE QeF Qe2 QbCV QJs QbCi QbCh QbBf QhT Qa2 QmC Qag Qbx Qbw QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx QgA Qro Qqm QXx Qbg Qde QbCT QbCU Qaj Qau Qb3 QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QSN QtZ Qj8 QKI QIi QwH QnH QxX Qba Qgn QbCN QSk QLn.

Import QbPz QbQ0 Qpm Qd8 QDx QGt QbCO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yg6r {F}(s t:state 64 F)ev rec:
YH ev ->globals t=globals s ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
YiG s ev rec ->YiG t ev rec.
Proof.
intros Fr G Keep((V&Cur&Empty&Stack) &Buf).
pose proof(YFD s t ev Fr Keep)as Fields.
split.
- unfold Ya3,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- apply(YiL s t ev);[rewrite G;reflexivity|intros i I;apply Fields;unfold YmJ in I;lia|exact Buf].
Qed.

Lemma Yg6s {F} root(start:state 64 F)ev rec fuel p:
mapped start ->YH ev ->Yef(effect_function YcH fuel)p=true ->
YdW root start(fun x=>YiG x ev rec)p.
Proof. intros M Fr Ch x r y At L E Fl;exact(Ysl p x y ev rec fuel r Ch(path_mapped _ _ _ _ M At)Fr L E Fl). Qed.

Lemma Yg6t input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->
YdW QG.entry_call start(fun x=>YiG x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr;set(P:=fun x=>YiG x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply YbMe;[exact(fun s t=>Ysm s t ev rec)| |].
- apply(Yg6k _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbMb.
+apply(Yg6s _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfNP input ctxt s0 k P D(fun x y=>Ysm x y ev rec)_ _).
*intros x y(G&H);exact(Yg6r x y ev rec Fr G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Yg6k _ x ev rec Mx Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity|exact Here].
Qed.

Lemma Yg6u input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->
YdW QG.entry_call start(fun x=>YiG x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr;set(P:=fun x=>YiG x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply YbMe;[exact(fun s t=>Ysm s t ev rec)| |].
- apply(Yg6k _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbMb.
+apply(Yg6s _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfMR input ctxt s0 k P D(fun x y=>Ysm x y ev rec) (fun x y G H=>Yg6r x y ev rec Fr G H)_).
intros u z r Mu Seen Push Good;refine(Ysl YdDZ u z ev rec 2 r _ Mu Fr Seen Push _);[vm_compute;reflexivity|].
destruct r;exact Good||contradiction.
Qed.

Theorem Yg6v input ctxt s0 k s t ev rec(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdW QG.entry_call start(fun x=>YiG x ev rec)body ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiG s ev rec ->
evaluate(YA,s)=(None,t) ->YiG t ev rec.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(YdeJ s t ev rec op Fetch M Fr Gap Live);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(YM9 s _ ev rec eq_refl Live)Body);destruct o;exact Flow||contradiction.
Qed.

Theorem Yg6w input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatcher s ->YZJ op=true ->Ya s(strlit "op")op ->
YH ev ->YiG s ev rec ->
evaluate(dispatcher,s)=(r,z) ->Yaf r ->YiG z ev rec.
Proof.
intros D start At Check Arg Fr Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>YiG x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ysm x y ev rec Eq)).
refine(YdAG dispatcher s P T YfMK _ Ms 5 op s z r Check Arg(reached_root _ _)Live Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- exact(Yg6k dispatcher s ev rec Ms Fr site f args Eff Here).
- exact(YfMJ input ctxt s0 k dispatcher s P D At(fun x y G H=>Yg6r x y ev rec Fr G H)site f args Ws Here).
Qed.

 
Theorem Yg6x input ctxt s0 k s t(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(w2w b)) ->
In(w2n b)YfUX ->mapped s ->
evaluate(YA,s)=(None,t) ->YFN s ->YFN t.
Proof.
intros D start Root Fetch Member M Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Member as[B|[B|Arith]].
- change(eval s Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct tload_nullary_route as(R&Fn).
exact(Yg6v input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg6t input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- change(eval s Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct calldata_nullary_route as(R&Fn).
exact(Yg6v input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg6u input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- assert(C:YZJ(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Reach.
apply(YdeJ s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Call].
intros z r Run Good;exact(Yg6w input ctxt s0 k _ z ev rec(w2w b)r D Reach C eq_refl Fr(YM9 s _ ev rec eq_refl L)Run Good).
Qed.
End QbQ1.

Module Qr8.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz QtZ.
Import BBJump QbQ0 QCs.

Import BBSwap QbQ1.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yg6y {F}(start:state 64 F)lower:=
Yg6h start lower(fun s _=>YfVS s) /\
Yg6h start lower(fun s _=>Y7R true s) /\Yg6h start lower(fun s _=>Yg44 s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yq5(dec_clock x)y j ->YbR start y).

Theorem residuals7_of_8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg6y start lower ->Yg6q start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg6x input ctxt s0 k a u b D Site Fb Member(path_mapped _ _ _ _ M Site)Body La).
Qed.

 
End Qr8.

Module QbQ2.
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
Import Qnr QlJ QdH QQC QSo Qcg QdP Qbg Qas QdX QXx Qn5 QakH Qyr QQZ Qqn Qba QwW Qd4 Qb3v Qkw QqE QSW Qlc QhY Qfv QEo QVC QMU Qoy QoH QkF.

Import Qd9 QD8 QeV QjR.


Import QbPO Qj8 QgA Qh7 Qqx Qro Qb3 QVb Qqm Qbz QwH QaX Qc4 Qb4 QCi QCZ QbB.


Import Q89 Qb43 Qi5 QbPz Qpm Qd8 QDx QGt.

 
Lemma Yg6z {F}(s:state 64 F)ev rec site f args cost p ls rt r z:
YrE f=Some cost ->mapped s ->YH ev ->YN site f args ->YiG s ev rec ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
YiG z ev rec.
Proof.
intros Price M Fr Here L Entry Run Good;pose proof Entry as(vs&Args&Look&_).
unfold YrE in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
exact(Yg6k site s ev rec M Fr site(strlit "stack_pop")args ltac:(vm_compute;reflexivity)Here s p ls rt r z(reached_root _ _)L Entry Run Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
set(en:=set_locals ls(dec_clock s))in*.
pose proof L as((Ev&_) &_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(YwW en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yq by lia;lia).
destruct L as((V&Cur&Empty&St) &Buf);split.
+unfold Ya3,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct St as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Keep by lia;now rewrite G.
+apply(YiL s z ev);[rewrite G;reflexivity|intros i I;apply Keep;unfold YmJ in I;lia|exact Buf].
Qed.

 
Theorem Yg70 {F}(s t:state 64 F)(b:word 8):
mapped s ->YtV s b ->eval s Yaq=Some(ValWord(w2w b)) ->
evaluate(YA,s)=(None,t) ->YFN s ->YFN t.
Proof.
intros M(ev' &Act&Short)Fetch Run(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
pose proof L as((V&_) &_);unfold YF in Act,V;rewrite V in Act;injection Act as<-.
apply(YdeJ s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Run].
intros z r Step Flow.
assert(Calls:forall site(x:state 64 F)f args cost,YrE f=Some cost ->mapped x ->YH ev ->YN site f args ->
forall p ls rt r0 y,YiG x ev rec ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r0,y) ->Yaf r0 ->YiG y ev rec)
by(intros site x f args cost Price Mx Fx Here p ls rt r0 y Lx Entry Call Good;exact(Yg6z x ev rec site f args cost p ls rt r0 y Price Mx Fx Here Lx Entry Call Good)).
exact(Yesi ev rec(fun x=>YiG x ev rec)(fun x H=>proj1 H)(fun x y E=>Ysm x y ev rec E)Calls
(Ya0 s(w2w b))z(w2w b)r Short eq_refl M Fr(YM9 s _ ev rec eq_refl L)Step Flow).
Qed.
End QbQ2.

Module Qsa.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz QtZ.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.

Import Qr8 QbQ2 QAu Qi5.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yg71 {F}(start:state 64 F)lower:=
Yg6h start lower(fun s _=>YfVS s) /\Yg6h start lower(fun s _=>Y7R true s) /\
(forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yq5(dec_clock x)y j ->YbR start y).

Theorem Yg72 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg71 start lower ->Yg6y start lower.
Proof.
intros D start U P(Byt&Wid&Short);split;[exact Byt|split;[exact Wid|split;[|exact Short]]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:YtV a b)by(exists ev';exact(conj Act Cell)).
exact(Yg70 a u b(path_mapped _ _ _ _ M Site)Sa Fb Body La).
Qed.

 
End Qsa.

Module QbQ3.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QSN QtZ Qj8 QSk QKI QxX QIi QwH QnH.

Import QLn QTL QN3 QbM QCi QU3 Qlx QDe QP7 Qff Qbz QcA.

Import QCZ QE0 QGt Qpm.

 
Theorem Yg73 {F} wide(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w(Y5z wide))) ->mapped s ->Y8 s ->
Yay s ev rec ->Yad s ev/\YKj(memory s)ev=true ->
evaluate(YA,s)=(None,t) ->YFN s ->YFN t.
Proof.
intros Fetch M Arena L(Buf&Check)Call(ev' &rec' &Fr&Gap& (St' &_)).
pose proof L as((V&Cur&_) &_);destruct St' as(V' &Cur' &_).
unfold YF in V,V';rewrite V in V';injection V' as<-;rewrite Cur in Cur';injection Cur' as<-.
apply andb_true_iff in Check as(Al&Low).
assert(Aligned:Ydy s ev)by(exists(Yaa(memory s)ev 32);split;[apply Ybp|now apply N.eqb_eq]).
assert(Safe:YfO2 wide s(Yaa(memory s)ev 32)(Yaa(memory s)ev 64))by(left;now apply N.ltb_lt).
destruct(YfVP wide s ev rec Fr(proj1 L)Buf Aligned Safe)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct(YfOY wide s t ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as((Lt&_) &Bt).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Lt)|exact Bt]]].
Qed.
End QbQ3.

Module Qsb.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz QtZ.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 QAu Qi5.

Import Qsa QbQ3 QCZ.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yg74 {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yq5(dec_clock x)y j ->YbR start y.

Lemma Yg75 input ctxt s0 k lower wide:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg6h start lower(fun s _=>Y7R wide s).
Proof.
intros D start U P head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Pw as((pc' &Pc' &Fs) &Fields);rewrite Pc in Pc';injection Pc' as<-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct Bx as(ev&rec&tail&root&stack&L&_).
exact(Yg73 wide a u ev rec Fs(path_mapped _ _ _ _ M Site)Arena(Yer x a ev rec eq_refl L)(Fields ev(proj1(proj1 L)))Body La).
Qed.

Theorem Yg76 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg74 start lower ->Yg71 start lower.
Proof.
intros D start U P Short;split;[exact(Yg75 input ctxt s0 k lower false D U P)|split;[exact(Yg75 input ctxt s0 k lower true D U P)|exact Short]].
Qed.

 
End Qsb.

Module Qrv.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz QtZ.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 QAu Qi5 Qsa QbQ3 QCZ.

Import Qsb BBPc.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yg77 {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
YbS(dec_clock x)y j ->YbR start y.
Definition Yg78 {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->YbR start y.
Definition Yg79 {F}(start:state 64 F)lower:=Yg77 start lower/\Yg78 start lower.

Theorem Yg7A input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg79 start lower ->Yg74 start lower.
Proof.
intros D start U P(Clean&Disp)head x y j At Past On Run Next Cut Bx W AS.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YbS(dec_clock x)y j))as[Cln|NC];[exact(Clean head x y j At Past On Run Next Cut Bx W Cln)|].
destruct(Yg6b _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Y9o(w2n fp)(globals(Ybm(Ya5(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybm(Ya5(dec_clock x))pc)p s ->
YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6P start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6W _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
destruct(YRK(Ybm(Ya5(dec_clock x))pc)u Body)as(op&Fetch).
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End Qrv.

Module QbQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn QbP Qgy QJp QLg QkA Qfb Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QeF Qap QZ Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QbBs Qd8 QbC6.
Import QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import Qnz QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe Qi7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yg7B {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE(output_body rev)e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,YfP2 x z ev ->P x ->P z) ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(output_body rev,e)=(o,y) ->YaW o ->P y/\Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDl e x z ev rec D Bx))).
assert(ObsOut:forall a,YNB ev rec a ->forall i,List.In i YQi ->Ylw(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold Ylw;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfP2 x z ev ->Q x ->Q z).
{ intros x z K(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YfP7 x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfP8 x z ev Fr K Bf)|exact(YfP9 x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine((YAa(output_body rev)e Q T _(YoW _ _ Q T Y91 _ M 5)M YfKe _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y91 in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfPD x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfPD x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfKh _ Mark)as(i&Off& ->).
destruct(YfKq e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YQi)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.

Import QDx Qpm Qd8 QDe.

 
Lemma Yg7C {F}(start e y:state 64 F)(rev:bool)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(output_body rev,e)=(o,y) ->YaW o ->Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Be Ae Run Flow.
refine(proj2(Yg7B start e y rev ev rec(fun _=>True)o Cs Root M Fr Gap _ _ _ _ Logic.I Se Be Ae Run Flow));repeat intro;exact Logic.I.
Qed.

 
Theorem Yg7D input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w(YKQ rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->evaluate(YA,s)=(None,t) ->
Ydw s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;split;[exact(YfPO input ctxt s0 k s t rev ev rec D Root Fetch M Fr Gap Sx Buf Arena Call)|].
set(en:=Ya0 s(n2w(YKQ rev))).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeJ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfKi rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaW o)by(destruct o;exact Flow||contradiction).
destruct(Yg7C start(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQ4.

Module Qqk.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz QtZ.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 QAu Qi5 Qsa QbQ3 QCZ.
Import Qsb BBPc.

Import Qrv QbQ4 QiR.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma Yg7E {F}(start x y u:state 64 F)pc:
YbR start x ->evaluate(YV,dec_clock x)=(None,y) ->y=YjJ(dec_clock x)u pc ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(forall ev rec,Yay(Ybm(Ya5(dec_clock x))pc)ev rec ->
Yad(Ybm(Ya5(dec_clock x))pc)ev ->YH ev ->w2n rec+104<=w2n ev ->
Ydw(Ybm(Ya5(dec_clock x))pc)u ev rec/\Yad u ev) ->
YbR start y.
Proof.
intros Bx Run Ey P2 Loc.
pose proof Bx as(ev0&rec0&tail&root&stack&L0&_&_&_&_&Buf0&_).
pose proof L0 as((V0&Cur0&_) &_& (e&c&E&C&Fe&Low&G&_)).
pose proof(eq_trans(eq_sym E)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cur0)as Q;injection Q as ->.
destruct(Loc ev0 rec0 L0 Buf0 Fe G)as(Bk&Bu).
apply(Yg6Y start(dec_clock x)y(Yg6X start x Bx)Run).
- intros ev rec L Fr Gap;pose proof L as((V&Cu&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym Cu)Cur0)as Q;injection Q as ->.
subst y;exact Bk.
- intros ev Act;subst y;pose proof Bk as(((Vu&_) &_) &_).
pose proof(eq_trans(eq_sym Act)Vu)as Q;injection Q as ->;exact Bu.
- exact P2.
Qed.

 
Definition Yg7F {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->YbR start y.
Definition Yg7G {F}(start:state 64 F)lower:=Yg77 start lower/\Yg7F start lower.

Theorem Yg7H input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg7G start lower ->Yg79 start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
assert(Out:forall rev,w2n op=YKQ rev ->YbR start y).
{ intros rev E;unfold w2w in Fetch;rewrite E in Fetch.
apply(Yg7E start x y u pc Bx Run Ey P2).
intros ev rec L Buf Fr Gap.
exact(Yg7D input ctxt s0 k a u rev ev rec D Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap L Buf Arena Body). }
destruct(N.eq_dec(w2n op)243)as[E|N1];[exact(Out false E)|].
destruct(N.eq_dec(w2n op)253)as[E|N2];[exact(Out true E)|].
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End Qqk.

Module QbQ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn QbP Qgy QJp QLg QkA Qfb Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe.

Import Qnr QaJ QeF Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Q4m QbBs QbC6 Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qap QdX QhP QqB QbM QdH QaF Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import alist.
Import QbCr QqB QbCs QbCt QbCu QTj Qng.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yg7I {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj3 mark(effect_function YVL 5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yjm e x ev rec ->evaluate(q,x)=(r,z) ->YaW r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(body,e)=(o,y) ->YaW o ->P y/\Yjm e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDl e x z ev rec D Bx))).
refine((YAa body e Q T _(YoW _ _ Q T YVL _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YVL in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Import QDx Qpm Qd8 QDe.

Lemma Yg7J {F}(start e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YMF e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yay e ev rec ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YMF,e)=(o,y) ->YaW o ->Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
refine(proj2(Yg7I start e y YMF YfPR ev rec(fun _=>True)o rdc_copy_checked Cs Root M Fr Gap _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
intros q Mark x r z At Bx Body Fl;exact(YfPe e ev cur gas M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
Qed.

 
Theorem Yg7K input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfPm input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=Ya0 s(n2w 62)).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeJ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YMF FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YMF(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaW o)by(destruct o;exact Flow||contradiction).
destruct(Yg7J start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.

 
Lemma Yg7L {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj3 mark(effect_function(YfPr w)5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yjm e x ev rec ->evaluate(q,x)=(r,z) ->YaW r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->YN site w args ->Yjm e x ev rec ->
QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(body,e)=(o,y) ->YaW o ->P y/\Yjm e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDl e x z ev rec D Bx))).
refine((YAa body e Q T _(YoW _ _ Q T(YfPr w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfPr,YVL in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Lemma Yg7M {F}(start e y:state 64 F)ev rec cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YGO e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
Yay e ev rec ->evaluate(YGO,e)=(o,y) ->YaW o ->Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Se Run Flow.
refine(proj2(Yg7L start e y YGO(fun _=>false)(strlit "buffer_read")ev rec(fun _=>True)o reader_checked Cs Root M Fr Gap _ _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfPq e ev cur gas bs M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
Qed.

 
Theorem Yg7N input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(Y2A data)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfQ4 input ctxt s0 k s t data ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeJ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Step Flow.
apply(YfQ0 s t data _ z r M Fetch Call(fun x y E=>Ysm x y ev rec(f_equal(@Yy _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaW o)by(destruct o;exact Good||contradiction).
destruct(Yg7M start e y ev rec cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(Yer s e ev rec MG Sx)Body Fl)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQ5.

Module QbQ6.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import Ql4 QbCA QbCD Qhw QXd QM7 Qff Qel Qa2 QjD QbCK QbCJ QbCH Qr7 Qe8 QqL QfF QQ9 QbDo QbCG QbDm Qng QbDp QbCL QbDq QbDr Qon QbU Qbm QdQ Qi3 QaO Qjq QaL QkF QcW Qbp QbX QdB Qf4 Qkr QkD QdL Qhz Qbh Qa8 QaU QhL QeY Qeo QeZ QaJ Qlu QaE Qat Qbq.


Import QJa QJe QII QK3 Qdy QKy.

Import Qwk QadF Qxa Q7F Qjp Qrs QbCQ QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn Qgy QJp QLg QkA Qcz QcO QbB Qa4 Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j Qiu QbCW Qu5 QDS Qbw QKI QbCO QBl Qgl Qbu QbCP QVd QjR Qkw Qgw QaFW QxS QaX Qb4 Qep Qdt QRi QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo QbCp QE0 Qc2 Q7E QGw QnL Qgn Qcg QaZ Qa6 QaG Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qba Qar0 Q4w Q6l Q5Q QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx Q4m QyK QbBs Qd8 QbC6 QbC3 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qap QbC9 QdX QhP QbM QdH QaF Qbz QcA Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7 QbCr QqB QbCs QbCt QbCu QTj.
Import list.
Import alist.
Import extra.
Import QpA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yg7O {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start Yvx e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE Yvx e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->
Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Yo e hp0 ->w2n hp0<=scratchStart ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yvx,e)=(o,y) ->YaW o ->P y/\Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec/\Yo x hp0).
assert(T2:forall x z,Yy z=Yy x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YDl e x z ev rec D Bx)|unfold Yo in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YAa Yvx e Q T _(YoW _ _ Q T YfVa _ M 5)M YfLU _ Yvx mcopy_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfVa,YVL in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yvx e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yvx e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yvx e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Vx(Ybp _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfLV in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfVZ x z r Cx Body Fl)as ->.
destruct(YfVY x z hp0 Cx Hx Body)as(Hz&Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yo in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk&Bf&Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb&cc&tp&_&_&Tp&Tr&_).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside&Closed&RootS).
pose proof(YMG _ _ _ _ _ _ Outside Closed RootS(proj1 M)(Yn _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybp _ _ _)(Ybp _ _ _)L(Ybp _ _ _)
G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.

Import QDx Qpm Qd8 QDe.

Lemma Yg7P {F}(start e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start Yvx e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yay e ev rec ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(Yvx,e)=(o,y) ->YaW o ->Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
refine(proj2(Yg7O start e y ev rec hp0 cur gas(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Lc Gc Gc2 Alc Rfc Ptr High Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.

 
Theorem Yg7Q input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yay s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfVm input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=Ya0 s(n2w 94)).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeJ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Yvx FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yvx(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaW o)by(destruct o;exact Flow||contradiction).
destruct(Yg7P start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQ6.

Module QbQ7.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qu5 Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon Qe8 QqL Qaf QbCL Qbq Qd4 Qbu QfF QQ9 QsP QT QU QIT Qa0 Qa1 QaP QaG Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ Qa8g QFQ Qay Qip QtG Qa8h Qo0 Qbc Qow QcX.
Import Qex QQt Qa5o Qa5n ProtectedGlobal Qa3 QzH Qak QaK QZ.
Import QfE Qaw Qa8i QN Qsw QBT QFA Qdy Qfo Qam Qul QPr QaO Qae Qhq QdI QyZ.
Import alignment.
Import Q3F Qcb QyZ QfE Qfo QbJ Qr5 QFU Qel.


Import Qhw.


Import QbK QnG Qh2 QbDo QbCG QbDm Qng QbDp QbCL QbDq QbDr Qon QbU Qbm QdQ Qi3 QaO Qjq QaL QkF QcW Qbp QbX QdB Qf4 Qkr QkD QdL Qhz Qbh Qa8 QaU QhL QeY Qeo QeZ QaJ Qlu QaE Qat Qbq.


Import QJa QJe QII QK3 Qdy QKy.

Import Qwk QadF Qxa Q7F Qjp Qrs QbCQ QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn Qgy QJp QLg QkA Qcz QcO QbB Qa4 Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j Qiu QbCW Qu5 QDS Qbw QKI QbCO QBl Qgl Qbu QbCP QVd QjR Qkw Qgw QaFW QxS QaX Qb4 Qep Qdt QRi QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo QbCp QE0 Qc2 Q7E QGw QnL Qgn Qcg QaZ Qa6 QaG Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qba Qar0 Q4w Q6l Q5Q QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx Q4m QyK QbBs Qd8 QbC6 QbC3 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qap QbC9 QdX QhP QbM QdH QaF Qbz QcA Qi7 Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m QbCr QqB QbCs QbCt QbCu QTj.
Import list.
Import alist.
Import extra.

Import QpA QbEJ QbEK Qcb Qan QCd QUM Qpz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yg7R {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE Yrh e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n Yz ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
Yo e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yz ->
FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yrh,e)=(o,y) ->YaW o ->P y/\Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec/\Yo x hp0/\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yy z=Yy x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDl e x z ev rec D Bx)|]].
unfold Yo in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YAa Yrh e Q T _(YoW _ _ Q T Y91 _ M 5)M YfQ7 _ Yrh YfQV e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y91 in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfQW x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yrh e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfQW x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yrh e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfQX x z args Yc9 ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfQ8 in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjm e y' ev rec)by(apply(Y5g e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yo in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YQB Yrh e Q(strlit "stack_push")).
{ unfold YQB;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(Yj7 Yrh e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfQZ y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(Ybx(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YCU y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Yddl(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfQY(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yo in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YO3(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YQB Yrh e Q(strlit "pc_add")).
{ unfold YQB;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfQW y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(Yj7 Yrh e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(YiL y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGm y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfQU x z r Q Yrh e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.

Import QDx Qpm Qd8 QDe.

Lemma Yg7S {F}(start e y:state 64 F)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yay e ev rec ->Yad e ev ->Y8 e ->Y24 e ->
evaluate(Yrh,e)=(o,y) ->YaW o ->Yjm e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(proj2(Yg7R start e y ev rec hp0 Yc8 Yc7(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.

 
Theorem Yg7T input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yay s ev rec ->Yad s ev ->Y8 s ->Y24 s ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call.
split;[exact(YfYB input ctxt s0 k s t ev rec D Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call)|].
set(en:=Ya0 s(n2w 32)).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeJ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct YfY7 as(cost&R);pose proof YfY6 as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]Yrh FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yrh(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaW o)by(destruct o;exact Flow||contradiction).
destruct(Yg7S start(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Sx Buf Arena Rdy Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQ7.

Module BBCopy.
Import QY.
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
Import Qiy Ql9 Qcm QbI Qau QdO QaL Qbe QaX Qro Qh9 Qa4 QbB QKL QkA QL9 Qk1 QN6 Qqm Qcg Qcz Qav Quj Qnc QcO QwM Qg7 QgH Qd4 Qbn QPK QbE QaK QNg Qat QaE QnO Qgy Qt7 Qag Qeh Qay QI2 QwJ QdP Qbq Qbg QcD Q1l QaM Qbw Qiu QbNp QU Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QNg QlN Q6b Qd8 Qiy QqT.

Import Qe3 Qr6 Qb7 Qi2 QGe QaB Qay.

Import Qps Qjo QaD QIC QIK QoR QdH QdX QIf Qwb Qtn QaI Qk3 QDx Qpm QRR QGt Q2u Q2I QVk.

Import Q0x QbT Qh9 QbDl QUf QCZ QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QN3 QbM Qr7 QaM QbPO QoH Qx9 Q3r QU3 QH5 QrL Qwo QbPd Q7f QeC QbPv QdK Qai QmD QVo QCi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qxl QvQ QAC Qro Qde Qh9 QyA QmU Qew Q2z QbPT QbPU Qcy QbPV QwL QkA QkN QbPS Qis QjC QjJ Qnh QjS QsH QeA Qb5 Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai Qdk QbX Qaf Qqv QNs QNJ Qah Qce QVo QCi QaF Qag Q89 QoH Qi5 Qak QaX Qb4 Qep QaJ Qc4 Qj8 QgA Qb3 QaL Qat QaE Qap Qd9 Qav Qbm QnX QAu QeC.

Import Relations.
Import QoS QP7 QbB QAu Qai Qde QaM QcO Qr7 Qbe QaX QU QaF QZ Qbz QiN Qep Qba Qaa Qab Q3r QY Qa4 Qcm QbI QnX QCC Qvf QaL Qwo QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Import panSem.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac QJp Qcg.
Import lemmas.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.


Import Qpt Qce QCI QjB Qph QbX Qrg Qcx.

Import QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB QiN QaX Qc4 QvX Qd1 QeF QcK Qe2 Qeo Qbq QaD Qbf Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qbu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QqE Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm Qai Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf QbM Qdg QU3 QbB Qj8 QkN QFh Qh7.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qnh QG Qav Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qbe QaX Qta Qwr QY QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r Qcy QgA QVo QoI.
Import Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.


Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz QtZ.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 QAu Qi5 Qsa QbQ3.
Import Qsb BBPc.
Import Qrv QbQ4 QiR.

Import Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QcA QTj.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition Yyf(mem:YDc)(ev:word 64):bool:=
(w2n(Yaa mem ev 32)mod 32=?0) && (w2n(Yaa mem ev 64)<=?200000000).
Definition Yd8 {F}(s:state 64 F):=forall ev,YF s ev ->Yyf(memory s)ev=true.

Lemma YuG {F}(s:state 64 F)ev:Yad s ev ->Y8 s ->Yyf(memory s)ev=true ->
Yj s ev 32=Word(Yaa(memory s)ev 32) /\Yj s ev 64=Word(Yaa(memory s)ev 64) /\
w2n(Yaa(memory s)ev 64)<=200000000/\w2n(Yaa(memory s)ev 32)mod 32=0/\w2n(Yaa(memory s)ev 32)<=scratchEnd.
Proof.
intros Buf(hp&fp' &sp& (Hp&Fp' &Sp) & (_&_&_&FS&SE&_))C.
unfold Yad in Buf;cbv zeta in Buf;destruct Buf as(fp&Fp&Lo&Len&Fit).
unfold Yyf in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
rewrite Fp in Fp';injection Fp' as<-.
split;[apply Ybp|split;[apply Ybp|split;[exact G|split;[exact A|lia]]]].
Qed.

 
Definition Yg7U {F}(start:state 64 F)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->~(w2n op=32/\Y24(dec_clock x)) ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->YbR start y.
Definition Yg7V {F}(start:state 64 F)lower:=Yg77 start lower/\Yg7U start lower.

Theorem Yg7W input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yg7V start lower ->Yg7G start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Rlo:forall ev rec,Yay a ev rec ->scratchStart<=w2n rec).
{ intros ev rec L;pose proof L as((V&Cu&_) &_& (e&c&E&C&_&Low&_)).
pose proof(eq_trans(eq_sym E)V)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cu)as Q;injection Q as ->;exact Low. }
assert(Lift:(forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Ydw a u ev rec/\Yad u ev) ->YbR start y)by exact(Yg7E start x y u pc Bx Run Ey P2).
assert(Prep:forall wide,(Yd8(dec_clock x)) ->eval a Yaq=Some(ValWord(n2w(Y5z wide)))->Y7R wide(dec_clock x)).
{ intros wide Ready Fs;split;[exists pc;split;[exact Pc|exact Fs]|].
intros ev Act;pose proof Bx as(ev0&rec0&_&_&_&L0&_&_&_&_&Buf0&_).
pose proof(eq_trans(eq_sym Act)(proj1(proj1 L0)))as Q;injection Q as ->.
pose proof(Ready ev0 Act)as C;unfold Yyf in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
split;[exact Buf0|apply Ye4S;[exists(Yaa(memory(dec_clock x))ev0 32);split;[apply Ybp|exact A]|exact G]]. }
destruct AS as(((AML&Pb) &Pw) &Sh).
destruct(classic(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)))as[(Mem&Ready)|NCp].
- unfold w2w in Fetch.
destruct Mem as[E|[E|[E|[E|[E|[E|[]]]]]]];rewrite<-E in Fetch.
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuG a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7N input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuG a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7N input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuG a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7K input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuG a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7Q input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exfalso;destruct Pw as[Cl|NPw];[exact(NC Cl)|exact(NPw(Prep true Ready Fetch))].
+exfalso;destruct Pb as[Cl|NPb];[exact(NC Cl)|exact(NPb(Prep false Ready Fetch))].
- destruct(classic(w2n op=32/\Y24(dec_clock x)))as[(E&Rd)|NK].
+unfold w2w in Fetch;rewrite E in Fetch.
apply Lift;intros ev rec L Buf Fr Gap.
exact(Yg7T input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Rd Body).
+exact(Disp head x y j At Past On Run Next Cut Bx W pc u op(conj(conj(conj AML Pb)Pw)Sh)NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End BBCopy.

Module QbQ8.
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
Import QN Qap Qb8 Qpd QbM Qcg.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaI Qb8R QhE QY QBM QmF Qbz Qb9 Qad QaA Qas QajE.
Lemma YQz {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YeM bs pl rows n bo arr tx log builder msg fence first s ->YJR s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L) &_).
destruct(YTG s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.

Lemma Yg7X {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Ybz s msg ->YJR s bs tx msg ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya3 s child rec ->Yad s child ->Ybg s child msg ->
YeM bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yj s msg 152=Word(Yx a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yj s msg 160=Word(Yx b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya7 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya7 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Yaa(memory s)msg 152=Yx a)by(change(theWord(Yj s msg 152)=Yx a);now rewrite WordA).
assert(B:Yaa(memory s)msg 160=Yx b)by(change(theWord(Yj s msg 160)=Yx b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(Y7G s hp a child RA Floor)(Y7G s hp b child RB Floor))))))).
Qed.
End QbQ8.

Module QbQ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qaa Qbe QaX Qat QaE Qa4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab QaX.
Import Parameters.
Import SourceSemantics.
Import QWI Qaj QcO QbB Qbm QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbe.
Import Qdg BBPc QrY Qsb Qi5 QAu QbQ0 QbPz QbQ1 QUf QbQ2 QLn Qau Qai Qcz.
 
Theorem Yg7Y input ctxt s0 k lower head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
(Yq5(dec_clock x)y j ->YbR start y) ->
YbR start y.
Proof.
intros D start U P At Past On Run Next Cut Bx W Short.
apply(Yg6c input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W);[|exact Short].
intros pc u op a Pc Site Body Ey Fetch NAS NB La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yg6g(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- unfold w2w in Fetch;destruct E as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg6p false a u Ma Fetch Body La).
+exact(Yg6p true a u Ma Fetch Body La).
- unfold w2w in Fetch;destruct Jm as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg6m false a u Ma Fetch Body La).
+exact(Yg6m true a u Ma Fetch Body La).
- destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg6x input ctxt s0 k a u b D Site Fb Member Ma Body La).
- destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymq start x Yca lower M(Yae guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfVK a u Ma Arena F81 Body La).
- exact(Yg75 input ctxt s0 k lower false D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Yg75 input ctxt s0 k lower true D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:YtV a b)by(exists ev';exact(conj Act Cell)).
exact(Yg70 a u b Ma Sa Fb Body La).
Qed.

Lemma Yg7Z {F}(s t:state 64 F)j:
Yq5 s t j ->YfYK s t j.
Proof.
intros(((([Clean|([Clean|(pc&b&Pc&Fetch&Bad&N86&N87)] &No)] &_) &_) &_) &_);
try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Nin:~List.In(w2n b)YfUX).
{ intro I;apply No;exists pc,b;auto. }
unfold YfUX,YfYI in*;cbn[List.In]in Nin|-*;intuition congruence.
Qed.
End QbQ9.

Module QbQA.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QrP Qas Qad QnZ Qxs Qb4C QtN QK4 QaI.
 
Lemma Yg7a(prior all:list table_instance):
exists selected,forall r,List.In r selected<->List.In r all/\Yf1 prior(Yx r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(Yf1 prior(Yx a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.

Definition packet_live {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,Yrl s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\
YQP lo prior/\
forall hp r,Yo s hp ->Ybe s hp r ->Yf1 prior(Yx r) ->
Yav(YcI x parent)r.

Lemma YKR {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists L,Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\
forall r,List.In r L ->Yav(YcI x parent)r.
Proof.
intros(prior& (rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor&Apart).
destruct(Yg7a prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YwK s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;apply Spec in J as(J&Reg).
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
exact(Apart hp r(proj1 Lay)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Reg).
Qed.
End QbQA.

Module QbQB.
Import QbNd.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QrP Qas Qad QnZ Qxs Qb4C QtN QK4 QaI QbQA Qaq.
Definition Yg7b {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior hp r b len c k,
Yrl s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\
YQP lo prior/\Yo s hp/\Ybe s hp r/\
Yf1 prior(Yx r) /\Yg0R s log address(Yx r) /\
YcI s parent b len/\
YZ r c k/\w2n b<w2n c+k/\w2n c<w2n b+len.

Lemma Yg7c {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
YjT s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo \/
Yg7b s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&Live&Floor).
destruct(classic(Yg7b s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo))as[Bad|Safe];[now right|left].
destruct(Yg0U s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Live)as(xs&Trim&Spec).
exists xs;split;[exact Trim|split].
{ intros p Hp;exact(Floor p(proj1(proj1(Spec p)Hp))). }
intros hp r Hp Ready Reg b len c k Packet Row.
unfold YU;destruct(N.lt_ge_cases(w2n b)(w2n c+k));[|right;lia].
destruct(N.lt_ge_cases(w2n c)(w2n b+len));[|left;lia].
apply Spec in Reg as(Reg0&Ref).
exfalso;apply Safe;exists prior,hp,r,b,len,c,k.
refine(conj Live(conj Floor(conj Hp(conj Ready(conj Reg0(conj Ref(conj Packet(conj Row _))))))));split;lia.
Qed.
End QbQB.

Module QbQC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QaI Qb9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QkU QaC Qth Qb4H Qxs QaR Qbt Qb8D Qb8f QtN QbQA QnZ Qb4D QSD Qd1 QQ QaA Qb4C QN Qac.
Local Opaque evaluate Yi.
Lemma packet_journal {F}(x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:
packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YcI x parent b len ->YFk x tx log b len.
Proof.
intros(prior&Rm&Fl&Clear)Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.

Lemma Yg7d {F}(x ep en:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YS bs pl rows n bo arr tx log builder fence first log YJ ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
evaluate(epilogue_call,x)=(None,ep) ->Yl en=Yl ep ->YIr x en log ->
(forall b len,YcI en parent b len ->YcI x parent b len/\
exists owns,Y7 x bs tx msg fence first owns/\owns b len) ->
packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros M Tx Ord Low Regs Before After Run Frame Pass Back(prior&Rm&Fl&Clear).
exists prior;split.
- apply(YIL ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame).
destruct(Y9k x ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YIL x ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YIL w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YIL x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YetO e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- split;[exact Fl|].
intros hp r Hp Ready Reg b len c k Alloc Seg.
destruct(Back b len Alloc)as(Old&owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YFk x tx log b len).
{ apply(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf3w x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(Yf1 prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Yf3y en log b len _ hp r(proj1(Pass b len _ Lo Size FitAll G))Hp Ready Reg c k Seg).
Qed.
End QbQC.

Module QbQD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdZ QT QU QY QOe Qpt QbLS Qui Qda QQ Qbn Qaa Qao Qa2 Q6I Qap QN Qak Qc0 Qel QcX Qhw QvX Qab Qoo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation body_finish:=(Yh guestFn_finish_child).

Lemma Yg7e {F}(en caller:state 64 F)popped off size:
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->
lreach body_finish en Yr9 caller ->
Ya caller(strlit "out_start")off/\Ya caller(strlit "out_size")size.
Proof.
intros Current Off Size At;cbn[Yh guestFn_finish_child body]in At.
Ltac next_output_binding At v Read:=
let Path:=fresh "Path" in destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Path&_)|(v&Read&Path)];
[discriminate Path|clear At;rename Path into At].
next_output_binding At rec ReadRec.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some rec)in ReadRec;rewrite Current in ReadRec;injection ReadRec as<-.
do 7(let v:=fresh "field" in let H:=fresh "read" in next_output_binding At v H;clear H).
next_output_binding At offset ReadOffset.
lazymatch type of ReadOffset with eval ?st _=Some _=>
assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st popped 72 off offset R Off ReadOffset)as ->;clear R end.
next_output_binding At count ReadSize.
lazymatch type of ReadSize with eval ?st _=Some _=>
assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st popped 80 size count R Size ReadSize)as ->;clear R end.
lazymatch type of At with lreach ?tail ?st _ _=>
split;unfold Ya;
[rewrite(YiH(strlit "out_start")tail st _ _ eq_refl At)
|rewrite(YiH(strlit "out_size")tail st _ _ eq_refl At)];
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end.
Qed.

Theorem Yg7f {F}(en caller:state 64 F)popped off size parent rec:
mapped caller ->YH parent ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->
lreach body_finish en Yr9 caller ->
(size=n2w 0 \/(YZZ parent rec caller/\Yd7(w2n rec)(globals caller) /\
forall len,Yj caller parent 32=panSem.Word len ->w2n off+w2n size<=w2n len)) ->
output_window caller rec.
Proof.
intros M Parent Current Off Size At Fit.
destruct(Yg7e en caller popped off size Current Off Size At)as(O&Z).
exists size;split;[exact Z|];destruct Fit as[Zero|(Comp&Order&Req)];[now left|right].
destruct Comp as((mem&len&cap&fp&Mem&Len&Cap&Fp&Upper&Used&_) &_&Ev&_).
destruct Order as(fp' &sp&Fp' &_&Ceiling&Floor);rewrite Fp in Fp';injection Fp' as<-.
specialize(Req len Len);exists mem,off;split;[|split;[exact O|]].
- exact(YeI caller parent 24 mem Ev(Ycf caller parent 24 M Parent ltac:(lia)eq_refl)Mem).
- pose proof(w2n_lt fp)as Word;rewrite wadd by lia;lia.
Qed.

Theorem Yg7g {F}(en caller:state 64 F)q f args popped off size rec:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->
(forall s,lreach body_finish en Yr9 s ->
size=n2w 0 \/exists parent,YH parent/\YZZ parent rec s/\Yd7(w2n rec)(globals s) /\
forall len,Yj s parent 32=panSem.Word len ->w2n off+w2n size<=w2n len) ->
lreach body_finish en q caller ->YN q f args ->bulk_f f=true ->YfWh caller f args rec.
Proof.
intros M Current Off Size Windows At Here Bulk;destruct(YfWi f Bulk)as[->| ->].
{ exfalso;pose proof(YfB _ _ _ _ _ _ At Here)as I;vm_compute in I;exact I. }
destruct(Yfth _ _ _ _ At Here)as(s&Scope&Copy).
apply(Yfta s caller q _ args rec(Yc2 _ _ _ _(proj1 M)Scope));try assumption.
destruct(Windows s Scope)as[Zero|(parent&Record&Rest)].
- destruct(Yg7e en s popped off size Current Off Size Scope)as(_&Z).
exists size;split;[exact Z|now left].
- exact(Yg7f en s popped off size parent rec(path_mapped _ _ _ _ M(Yac _ _ _ _ Scope))
Record Current Off Size Scope(or_intror Rest)).
Qed.
End QbQD.

Module QWp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QOe QP6 Qpt QvX QU QpO QaF QZ Qap Qbn QY Qa2 QbQD QJ QQ QT QN Qao Qaa Qab Qbz QcA Qc0 Qrj Qxx Qah ProtectedGlobal Qce.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yg7h {F}(en u:state 64 F)q args rec parent:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
memory en rec=panSem.Word parent ->YH parent ->
let base:=Yaa(memory en)parent 24 in
let off:=Yaa(memory en)rec 72 in
let size:=Yaa(memory en)rec 80 in
(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)en Yd4 ds ->
memory ds=memory en ->YF ds parent ->
(arm=Yjx \/arm=Yk0) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)en Yr9 s ->
eval s(YkV 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->
Yj s parent 24=Yj ds parent 24) ->
lreach(Yh guestFn_finish_child)en q u ->YN q(strlit "memcpy")args ->
YevL u args.
Proof.
intros M Cur Parent Fr base off size Fits Keep Site Here d src n Av.
destruct(Yftf en u q args Site Here)
as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg7e en s rec off size Cur(Ybp _ _ _) (Ybp _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Scope))as Ms.
destruct(YftZ s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YF s parent).
{ assert(K:keeps_key(strlit "ev")YmA arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(arm,ds)
(Yc2 _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yj s parent 24=panSem.Word base).
{ rewrite Same;unfold Yj;rewrite Mem;apply(Ybp en parent 24). }
pose proof(YeI s parent 24 base Es(Ycf s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
rewrite<-(n2w_w2n off)at 1;rewrite(Yq base(w2n off)Fit);lia.
Qed.

Import QaO QIg QbM.
Lemma Yg7i {F}(en:state 64 F)parent rec:
holds(suspended_output parent rec)(memory en) ->Yad en parent ->
0<w2n(Yaa(memory en)rec 80) ->
scratchStart<=w2n(Yaa(memory en)parent 24) /\
w2n(Yaa(memory en)parent 24)+w2n(Yaa(memory en)rec 72)<dimword 64.
Proof.
intros(_&_&Requested)(fp&Fp&Low&Len&Limit)Pos;split;[exact Low|].
destruct Requested as[Z|Fit];[rewrite Z in Pos;change(0<0)in Pos;lia|pose proof(w2n_lt fp);lia].
Qed.
End QWp.

Module QbQE.
Import Qk8.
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
Import QOe Qa2 QDz Qpt QjB QY QN QT Qpe QU.
Open Scope N_scope.
Import QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcZ QOb Qac QkB.
Lemma Yg7j {F}(e ds:state 64 F)rec parent previous kind msg:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->YiQ e rec parent previous kind msg ->kind<>n2w 2 ->
lreach(Yh guestFn_finish_child)e Yd4 ds ->
Yl ds=Yl(Yfj e parent previous).
Proof.
intros Cur(Par&Prev&Tag&_)Other R.
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[|exfalso;refine(Yftt _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yftt _ _ _ _ _ Rr);vm_compute;reflexivity].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>
assert(T:a=ValWord kind)by(apply(YEn sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
assert(P0:Yj e rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
lazymatch type of Ev1 with eval ?sn _=Some ?a=>
assert(Tp:a=ValWord parent)by(apply(YEn sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact P0|exact Ev1])end.
subst v1 v2.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
set(entry:=sn)in*;
assert(W:Ya entry(strlit "kind")kind/\Ya entry(strlit "parent")parent/\Ya entry(strlit "rec")rec)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity);
destruct W as(K&Pp&Re);
assert(NK:~Ya entry(strlit "kind")(n2w 2))by(unfold Ya in K|-*;rewrite K;intro Eq;apply Other;now injection Eq);
pose proof(YdEk entry mid NK Create)as Eq;subst mid end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pp in SetEv;
destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate].
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?expr]=>destruct(eval st expr)as[val|]eqn:Read in SetRec end;[|discriminate].
pose proof(YEn _ rec 8 previous val Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate].
reflexivity.
Qed.
End QbQE.

Module QbQF.
Import Qk8.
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
Import QOe Qa2 QDz Qpt QjB QY QN QT Qpe QU.
Open Scope N_scope.
Import QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yg7k {F}(e ds:state 64 F)rec kind:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->
lreach(Yh guestFn_finish_child)e Yd4 ds ->
FLOOKUP(locals ds)(strlit "kind")=Some(ValWord kind).
Proof.
intros Cur Tag R.
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[|exfalso;refine(Yftt _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yftt _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(YY9 _ _ _ _ SetRec)as(_&Lrec);destruct(YY9 _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(Ylt(strlit "kind")Ycr eq_refl _ _ None Create Logic.I).
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>
assert(T:a=ValWord kind)by(apply(YEn sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(f_equal(@Some _)T).
Qed.
Lemma Yg7l {F}(e:state 64 F)rec kind:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->kind<>n2w 2 ->
~(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true).
Proof.
intros Cur Tag Other(ds&w&R&Test&B).
cbn[eval]in Test;rewrite(Yg7k e ds rec kind Cur Tag R)in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite Z in Test;injection Test as<-;discriminate B.
Qed.
End QbQF.

Module Q29.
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
Import QOe QwB QQ5 QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW QrI Qrw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yg7m:=match Yd4 with Seq(If _ c _)_=>c|_=>panLang.Skip end.
Definition Yg7n:=match Yg7m with Dec _ _ _(If _ _ b)=>b|_=>panLang.Skip end.
Definition Yg7o:=match Yg7n with Seq _(Seq r _)=>r|_=>panLang.Skip end.


Example creation_set_retdata_shape:Yg7o=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Proof. reflexivity. Qed.

Definition Yg7p {F}(x u:state 64 F):=
(exists a b c,evaluate(YhR,x)=(None,a) /\evaluate(YUj,a)=(None,b) /\
evaluate(Ypu,b)=(None,c) /\evaluate(YoF,c)=(None,u)) \/
(exists a y args body ls rt val z,evaluate(Ydd,x)=(None,a) /\evaluate(Yg7o,a)=(None,y) /\
QJ.entry_call y(strlit "address_to_u256")args body ls rt/\
evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) /\u=set_var(strlit "av")val(set_locals(locals y)z)).

Lemma Yg7q {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(Yh guestFn_finish_child)e Ycr sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycr,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e Yd4 ds/\memory ds=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
Yg7p(set_var(strlit "empty")v ds)u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yftu e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(YY9 _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YY9 _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yfti _ _ _ _ SetRec)as(_&Krec).
destruct(Yfti _ _ _ _ SetEv)as(_&Kev).
pose proof(Ylt(strlit "parent")Ycr eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(Yh guestFn_finish_child)e Ycr sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycr,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e Yd4 d/\memory d=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yfte _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftd e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg7p.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&Pa3&Ra3)];[notsite Here|].
destruct(call_leaf _ _ _ _ _ _ Ra3 Logic.I)as(_& ->).
exists a,y;eexists;exists body,ls,rt,val,z;split;[exact Ea|split;[exact Ey|split;[exact En|split;[exact Run|reflexivity]]]].
Qed.

Import Qqg QcD QbK.
 
Definition Yg7r:=fold_left YaEw(map strlit["bswap64";"u256_from_be";"address_to_u256"])no_reads.
Lemma Yg7s {F}:@read_env F Yg7r.
Proof. exact(Yoz YaEw(@read_env F)(@YaEx F)_ _ Yg5). Qed.
Lemma Yg7t {F}(y z:state 64 F)args body ls rt val:code y=Yi ->
QJ.entry_call y(strlit "address_to_u256")args body ls rt ->
evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->memory z=memory y/\globals z=globals y.
Proof.
intros C(vs&_&Look&_)Run;rewrite C in Look.
assert(A:Yg7r(strlit "address_to_u256")=true)by(vm_compute;reflexivity).
pose proof(Yg7s _ A vs body ls rt Look(set_locals ls(dec_clock y))z _ C Run)as D.
exact(conj(f_equal fst D)(f_equal snd D)).
Qed.

 
Lemma Yg7u {F}(a y:state 64 F)(parent ew:word 64):
code a=Yi ->YF a parent ->YH parent ->FLOOKUP(globals a)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(Yg7o,a)=(None,y) ->YfTS a y parent/\YTd a y.
Proof.
intros C Ev Fr Emp E.
assert(K:YTd a y).
{ intros k I;refine(Yap k YfTg _(Yg7o,a)C _ None y E).
- exact(proj1(forallb_forall _ _)(proj1 YfTk)k I).
- revert k I;apply(forallb_forall(fun k=>keeps_key k YfTg Yg7o));vm_compute;reflexivity. }
split;[|exact K].
rewrite creation_set_retdata_shape in E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals a)(strlit "empty"))as[ve|]in Args;try discriminate Args.
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros w Hw;change(memory z w=memory a w).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Ydin en z parent ew rv C Ev eq_refl Emp Fr Run w Hw)end.
Qed.

 
Definition Yg7v:=Eval vm_compute in call_closure 5000[] (Qci.callees Ycr).
Definition Yg7w f:=existsb(fun g=>bool_decide(g=f))Yg7v.
Lemma Yg7x {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(Ycr,sn)=(r,mid) ->
FLOOKUP(globals mid)(strlit "evm_empty")=FLOOKUP(globals sn)(strlit "evm_empty").
Proof.
intros C E;refine(Yap _ Yg7w _(Ycr,sn)C _ r mid E);vm_compute;reflexivity.
Qed.

 





 





Theorem Yg7y {F}(e u:state 64 F)q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Ycr sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\exists hp,Yo mid hp/\w2n hp<=scratchStart) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
YF u parent/\Ygq u parent/\YdAH u parent.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg7q e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room&hp&Hp&Hpl).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Ygq x parent)
by(apply(Yftl mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YqZ x parent prev)by exact(YfTz mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg7x sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfTv x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
destruct(YfTs x u parent Px W K)as(Pu&Wu).
exact(conj(YHP _ _ _ K Evx)(conj Pu Wu)).
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydd _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YQ _ _ _ _ Ea Mx)as Ma.
destruct(Yg7u a y parent ew(proj1 Ma)(YHP _ _ _ Ka Evx)Fr(YfTo _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg7t y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfTS x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfTY _ _ _ _(YfTW _ _ _ Pa)Wy a0 H0). }
assert(K:YTd x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfTn _ _ _ Ka Ky k I). }
destruct(YfTs x w parent Px W K)as(Pu&Wu).
exact(conj(YHP _ _ _ K Evx)(conj Pu Wu)).
Qed.

Theorem Yg7z {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->Ygq e parent ->
YqZ e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Ycr sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\exists hp,Yo mid hp/\w2n hp<=scratchStart) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
YF u parent/\Ygq u parent/\YdAH u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yftm e u q args rec parent prev hp ew M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
exact(Yg7y e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Q29.

Module QbQG.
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
Import QOe QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 QSR Qa0 QwB Qk8 Qac.

Import QQ5 Q29 QyU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yg80 {F}(e ds:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(YhR,ds)=(None,a) /\evaluate(YUj,a)=(None,b) /\
evaluate(Ypu,b)=(None,c) /\u=c/\q=YoF) \/
(exists a,evaluate(Ydd,ds)=(None,a) /\lreach(Yh guestFn_finish_child)e Yt3 a/\u=a/\q=YoF).

Lemma Yg81 {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(Yh guestFn_finish_child)e Yd4 ds/\memory ds=memory e/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
Yg80 e ds q u.
Proof.
intros R Here.
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(YY9 _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YY9 _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ylt(strlit "kind")Ycr eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(Yftc sn mid gwz Test Message Create)as Same end.
destruct(Yfti _ _ _ _ SetRec)as(_&Krec).
destruct(Yfti _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yfte _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftd e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg80.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(YfB _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(YfB _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[exact Pa1|split;[reflexivity|rewrite Eq;reflexivity]]].
Qed.

 
Definition Yg82 {F}(x:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(YhR,x)=(None,a) /\evaluate(YUj,a)=(None,b) /\
evaluate(Ypu,b)=(None,c) /\u=c/\q=YoF) \/
(exists a,evaluate(Ydd,x)=(None,a) /\u=a/\q=Yg7o).

Lemma Yg83 {F}(e u:state 64 F)q args:
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(Yh guestFn_finish_child)e Ycr sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycr,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e Yd4 ds/\memory ds=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
Yg82(set_var(strlit "empty")v ds)q u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yftu e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(YY9 _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YY9 _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yfti _ _ _ _ SetRec)as(_&Krec).
destruct(Yfti _ _ _ _ SetEv)as(_&Kev).
pose proof(Ylt(strlit "parent")Ycr eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(Yh guestFn_finish_child)e Ycr sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycr,sn)=(None,mid) /\
lreach(Yh guestFn_finish_child)e Yd4 d/\memory d=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yfte _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftd e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg82.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(YfB _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(YfB _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[reflexivity|rewrite Eq;reflexivity]].
Qed.
End QbQG.

Module QbQH.
Import QWp QSR QP6.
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
Import QN Qap QQ QaO Qb8 Qpd Qn5 QbM QvS QwY Qar QbNi QY QT Q99 QOb QcZ QJN QeN QfN QUL Qcg Qoy QdB QbR QbQE QbQF Qk8 Qa2 QQ5 QwB Qd4 QaF Qao Qm0 QhE Qab QU QBM Qeo Qad Qpt Qrj QbQG QBj QbE5 QRK Qo2 QaU Qb5F QJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yg84 {F}(head s:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YeM bs pl rows n bo arr tx log builder msg fence first s ->
Ya3 s child rec ->YiQ s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->YTU s parent ->YH parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybg s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ycp s bs tx msg fence first[(parent,previous)] ->Yct s parent previous ->
YIA s parent bs pl rows n bo arr tx log builder msg fence first ->Yuu s parent fence ->
(forall q t args,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "memcpy")args ->
YevL t args) /\
(forall q t args,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "stack_push")args ->
YF t parent/\Ygq t parent/\YdAH t parent) /\
(forall q t args body ls rt r z,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "set_retdata")args ->
QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->
Yaf r ->handled_child_return(set_locals ls(dec_clock t))body r).
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor.
pose proof Stack as(Ev&Cur& (ew&Empty) &PS).
pose proof Link as(Par&_&Tag&_).
assert(Word:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
assert(Placed:Ygq s parent).
{ destruct PS as(b&sp&cap&fp&top&_&_&_&_&_&_&_&S&T&H&I&J).
destruct Saved as(b' &sp' &cap' &A&B&D&E&F1&F2&F3).
exists b',sp',cap',fp,top;repeat split;try tauto;lia. }
assert(Room:YqZ s parent previous)by(left;exact(proj1 SO)).
destruct(proj1(proj1 Gs))as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(R:YH child/\YpF s child).
{ destruct Joint as(_& (ev&rc&a&b&Fc&_&_& (V&_) & (h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&Rows) &L) &_).
unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
destruct(YTG s h bound child msg old fresh warm a b _ W Group Rows L)as(_&TA&TB).
split;[exact Fc|right;exists h,a,b;split;[unfold YeT in*;tauto|change(w2n h<=scratchStart)in Hi;exact(N.le_trans _ _ _ Hi(proj1 Fc))]]. }
pose proof(Yfu0 s child parent M Ev(proj1 R)Fr ltac:(lia)(proj2 R))as Roll.
assert(Merge:forall ds a,lreach(Yh guestFn_finish_child)s Yd4 ds ->memory ds=memory s ->
YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals s)k) ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart).
{ intros u v Ds Mem Act Keys0 Run.
pose proof(Yg7j s u rec parent previous kind message Cur Link Kind Ds)as Frame.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Ch:Ya u(strlit "child")child)by(unfold Ya;rewrite(YSX s u Ds);exact Ev).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Ds))as Mu.
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yiy) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yiy,YlS in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yu4;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yed u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YPw s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Cu:Ycp u bs tx msg fence first[(parent,previous)]).
{ eapply YfIc;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Yct u parent previous).
{ apply(Ynl s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yuu u parent fence)by(unfold Yuu,Yj;rewrite Mem;exact Floor).
pose proof(Y6D u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
destruct(Yg0i head u v child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Run)as(Gv&_&Fields).
destruct(proj1(proj1 Gv))as(h&_&_&_&Ptr&_&Hi&_).
split;[exact Fields|exists h;exact(conj Ptr Hi)].
}
split.
{ intros q t args Reach Here.
refine(Yg7h s t q args rec parent M Cur Par Fr(Yg7i s parent rec SO Buf)_ Reach Here).
intros ds arm u len D Mem Evd Which Run Scope Size Pos RoomSize.
exact(Yfty s rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge
ds arm u len parent rec D Mem Evd Which Run Scope Size Pos Cur RoomSize). }
split.
- intros q t args Reach Here.
refine(match Yftn s t q args rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge Reach Here with
|or_introl Bad=>False_rect _(Yg7l s rec kind Cur Tag Kind Bad)
|or_intror Good=>Good end).
- intros q t args body ls rt r z Reach Here Enter Run Flow.
destruct(Yg81 s t q args Reach Here)as[Bad|(ds&Ds&Mem&Act&Keys&Prefix)].
{ exact(False_rect _(Yg7l s rec kind Cur Tag Kind Bad)). }
pose proof(Act rec parent Cur Word)as Ed.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Ds))as Md.
assert(Keep:YF t parent/\parent_fields ds t parent).
{ destruct Prefix as[(a&b&c&Ea&Eb&Ec& -> &_)|(a&Ea&_& -> &_)].
- assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
pose proof(YQ _ _ _ _ Ea Md)as Ma.
pose proof(pre_keys YhR _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(pre_keys YnE _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YHP _ _ _ Ka Ed)as Ae.
exact(conj(YHP _ _ _ Kc Ae)(YfTX _ _ _ _(Roll ds a Ds Mem Ed Keys Ea)
(YfTa a c parent None(proj1 Ma)Ae Fr Acc))).
- exact(conj(YHP _ _ _(pre_keys Ydd _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)Ed)
(proj1(Merge ds a Ds Mem Ed Keys Ea))). }
destruct Keep as(Et&Ft).
assert(Zero:Yj t parent 216=panSem.Word(n2w 0)).
{ rewrite(Ft 216 ltac:(cbn;tauto));unfold Yj;rewrite Mem;exact(proj1 SO). }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Reach))as Mt.
destruct(YfWu t args body ls rt(proj1 Mt)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock t))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 Mt)Run). }
destruct(N.eq_dec(w2n nv)0)as[Z|NZ].
+assert(nv=n2w 0)by(rewrite<-(n2w_w2n nv),Z;reflexivity);subst nv.
eapply clear_retdata_case;[exact Et|exact Fr|exact Ln].
+eapply grow_retdata_case with(ev:=parent)(len:=nv)(cap:=n2w 0);[exact Et|exact Fr|exact Ln| |change(0<w2n nv);lia].
exact(YSg en parent 216 _ Mt Fr Et ltac:(cbn;tauto)Zero).
Qed.
End QbQH.

Module Q7s.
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
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV Q0K QPh QbU QbX Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh Qb5B Qb5A Qog QakF QakE QTG QvN QiA QbD QdW QbF Qhz Qe8.
Import alignment.

Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).


Theorem Yg85(call z:state 64 F)ev len cap rv:
mapped call ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YF call ev ->YH ev ->
Ya call(strlit "n")len ->eval call(Yba(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->
reg call ->exists dst,Yj z ev 144=Word dst/\Yj z ev 216=Word len/\
Yevi bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns z dst(w2n len) /\
reg z/\(forall a,watch a ->memory z a=memory call a).
Proof.
intros M Owned Room Before Ev Fr Arg Cap Grow Run Reg.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yp5 ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Ydgn call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydg4 call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)
as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Y9w hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity|
unfold top,Y9w,Yab;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
exists hp;split;[exact Destination|split;[exact Capacity|split]].
- refine(Yevl call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top(w2n len)
M Reg Owned Frame ltac:(lia)_ _);now rewrite Keys,FLOOKUP_UPDATE.
- split;[refine(YgG call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE|].
intros a A;apply Keep;pose proof(Fits _ _ Owned);pose proof(Before a A);lia.
Qed.

Definition Yg86(call:state 64 F)ev:=
Yj call ev 216=Word(n2w 0) \/exists dst cap,Yj call ev 144=Word dst/\Yj call ev 216=Word cap/\
Yevi bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).

Lemma Yg87(call:state 64 F)ev(len cap:word 64):
mapped call ->YF call ev ->YH ev ->Yg86 call ev ->
eval call(Yba(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->
exists dst,eval call(Yba(strlit "ev")144)=Some(ValWord dst) /\
Yevi bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Proof.
clear watch;intros M Ev Fr[Zero|(dst&saved&D&C&A)]Read NZ Fits.
- rewrite(QRK.YSg call ev 216 _ M Fr Ev ltac:(cbn;auto)Zero)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
- rewrite(QRK.YSg call ev 216 _ M Fr Ev ltac:(cbn;auto)C)in Read.
injection Read as<-;exists dst;split;[exact(QRK.YSg call ev 144 _ M Fr Ev ltac:(cbn;auto)D)|exact A].
Qed.




Theorem Yg88(x z:state 64 F)args body ls rt r ev:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YF x ev ->YH ev ->Ybh x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(forall len cap,Ya call(strlit "n")len ->eval call(Yba(strlit "ev")216)=Some(ValWord cap) ->
len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Yba(strlit "ev")144)=Some(ValWord dst) /\
Yevi bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->
evaluate(body,call)=(r,z) ->Yaf r ->step call z.
Proof.
intros M Owned Room Before Ev Fr(empty&Empty)Enter call Reuse Run Flow.
pose proof(YDz x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ynw(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QvN.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(Ye9 val Shape)as(len& ->).
destruct(YcF x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yp5 ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(decide(len=n2w 0))as[->|Nonzero].
- destruct(Y6L call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(YevG _ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Owned Room Before _ Run).
split;[intros;now rewrite G|intros a Low;exact(W a(Away a Low))].
- destruct(YCi call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(Yevk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
call z ev dst cap len rv M Room Before Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run). }
intros Reg;destruct(Yg85 call z ev len cap rv M Owned Room Before Ev Fr Arg Cap Grow Run Reg)
as(dst&_&_&_&Result);exact Result.
Qed.
End Retdata.
End Q7s.

Module QbQI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOt QcJ QiI QaR QQ QG Qad QJ Qac QU Qbp QaU QT QN Qae.
Open Scope N_scope.


Import Qb8W Qb8V Ql5 QnA Qbq.
Theorem Yg89 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:
let reg:=fun st=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached YDy s(Yh guestFn_set_code)en ->
Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->
w2n hp+w2n n<=w2n Yz ->Yo s hp ->Yf3W s en hp ->reg en ->
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->
reg fin/\forall a,watch a ->memory fin a=memory en a) ->
evaluate(YDy,s)=(r,t) ->YaW r ->reg s ->
reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf3R s t err(proj1 M)Run). }
2:{ exfalso;refine(YdP0 _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf3Y s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr
(YgG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec)as(Rt&W).
split;[exact(Yf9 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QbQI.

Module QbQJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay Qcx Qm0 Q57 Qag Qwg.
Theorem Yg8A {F}(s t:state 64 F)child ret:
Ya s(strlit "child")child ->evaluate(Yh guestFn_create_finish,s)=(Some(panSem.Return ret),t) ->
exists n(x u:state 64 F),Yj s child 128=panSem.Word n/\FLOOKUP(locals x)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\w2n n<=65536/\Ya x(strlit "n")n/\code x=code s/\memaddrs x=memaddrs s/\Yy x=Yy s/\Yy u=Yy t/\reached(Yh guestFn_create_finish)s YcQq x/\evaluate(YcQq,x)=(Some(panSem.Return ret),u).
Proof.
intros Kid Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(codeval&z&ReadCode&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nval&u&Read&Checks& ->).
lazymatch type of Checks with evaluate(Seq ?p ?q,?st)=_=>pose proof(YcQo p q st u ret eq_refl Checks)as Later;set(x:=st)in Later end.
assert(Reached:reached(Yh guestFn_create_finish)s YcQq x).
{ pose proof(reached_root(Yh guestFn_create_finish)s)as P.
destruct(YbNX _ _ _ _ _ _ _ _ _ P Run)as(v&end1&V1&P1&E1&_);rewrite ReadCode in V1;injection V1 as<-;rewrite Body in E1;injection E1 as<-.
destruct(YbNX _ _ _ _ _ _ _ _ _ P1 Body)as(v&end2&V2&P2&E2&_);rewrite Read in V2;injection V2 as<-.
lazymatch type of Checks with evaluate(Seq ?a ?b,?st)=_=>pose proof(YcQp a b st u ret eq_refl Checks)as G;
pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run a b st st G))as P3 end.
lazymatch type of Later with evaluate(Seq ?a ?b,x)=_=>pose proof(YcQp a b x u ret eq_refl Later)as G2;
exact(reached_child _ _ _ _ _ _ P3(seq_right_run a b x x G2))end. }
assert(V:FLOOKUP(locals x)(strlit "n")=Some nval)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Later;cbn[evaluate_body]in Later;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Later.
cbn[evaluate_body eval]in Later;rewrite V in Later;destruct nval as[[n]| | ];try discriminate Later.
cbn[ValWord word_cmp]in Later;rewrite word_lo_w2n in Later;change(w2n(n2w 65536:word 64))with 65536 in Later.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
- cbn iota in Later;rewrite(evaluate_eqn(Raise _ _))in Later;cbn[evaluate_body eval]in Later;destruct(FLOOKUP _ _)in Later;try destruct(_&&_)%bool in Later;discriminate Later.
- exists n,x,u;split.
2:{ split;[unfold x;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|]. split;[exact Small|split;[exact V|repeat split;try reflexivity;try exact Reached]].
cbn iota in Later;rewrite(evaluate_eqn panLang.Skip)in Later;exact Later. }
lazymatch type of Read with eval ?st _=_=>assert(K:Ya st(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid);
exact(Ymk _ _ _ _(QU.Ybd st _ _(n2w 128)K)Read)end.
Qed.
End QbQJ.

Module QbQK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QZ Qap Qae Qbp Qad QJ QQ QG QN QT Qbu QCk Qrq QGY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Yg8B {F}(x t:state 64 F)f args body ls rt r frame hp:
let call:=set_locals ls(dec_clock x)in
mapped x ->YF x frame ->YH frame ->YoY f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->
Yo call hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
table_heap_frame call t hp hp/\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals call)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals call)(strlit "bal_idx_accts").
Proof.
intros call M Active Fr Fee Enter Run Ptr A Cap.
pose proof(Yepy x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgR body call a(proj1 M)(YQ5 x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- constructor;[exact Ptr|exact Top|exact A|exact(conj(N.le_refl _)Cap)|apply G|apply G|exact D|exact B|exact Low];cbn;auto.
- split;apply G;unfold dispatch_names;cbn;intuition congruence.
Qed.
End QbQK.

Module QbQL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QavP QaF Qap QZ QGY QcJ QaR Qbp Qad QJ Qaf Qab Qaa QQ QG QT QN QbJ Qwe QdW Qam QaU Qd3 Qa3 Qah ProtectedGlobal Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yg8C f:=f=strlit "refill_frame_state_gas" \/f=strlit "frame_halt".

Theorem Yg8D {F}(s t:state 64 F)f args p ls rt child r:mapped s ->Yg8C f ->
QJ.entry_call s f args p ls rt ->YH child ->YF s child ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->Yaf r ->
forall h,Yo en h ->w2n h<=w2n Yz ->alignment.aligned 3 h ->
table_heap_frame en t h h/\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts").
Proof.
intros M Names Enter Fr Ev en Run Flow h Ptr Max Al.
destruct(YcF s t f args p ls rt r(proj1 M)
ltac:(destruct Names as[->| ->];vm_compute;reflexivity)Enter Run Flow)as[v ->].
assert(Check:Yepx p=true/\forall a,w2n a+8<=w2n h ->memory t a=memory en a).
{ destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
split;[vm_compute;reflexivity|intros a Low].
destruct(YCi en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YCi en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
apply(Yay9 en t child left spill v Ev L S Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yz)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia].
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(err&_&Err& ->).
split;[vm_compute;reflexivity|intros a Low].
destruct(YCi en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YCi en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(YayA en t child spent left err v Ev Err S L Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yz)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia]. }
destruct Check as(G&Words);unfold Yepx in G;rewrite forallb_forall in G.
assert(Globals:forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k).
{ intros k K;exact(YbG k _(Ybx k 4)p(G k K)en t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[constructor|split];try assumption;try(apply Globals;cbn;tauto).
- unfold Yo;rewrite Globals by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Max).
Qed.
End QbQL.

Module QbQM.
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
Import QJ Qaf Qac QT QN Qhu Qay Qam Qdk QaEz QaB QcK QU QQ QaK QaG QZ Qaa QaF Qi3 Q5p Qr6 Qe3 QdQ.
Open Scope N_scope.
Import Parameters.
Import Qac Qag QJ Qbw QdP Qbq QaU.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
 
Lemma Yg8E(Q:state 64 F->Prop)f args tag key h:tag=strlit "EvmErr" ->
(forall s body ls rt r z,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->
P s ->Q s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z) ->
YdW root start P h ->forall s r t,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->
P s ->Q s ->evaluate(panLang.Call(Some(None,Some(tag,(key,h))))f args,s)=(r,t) ->YaW r ->P t.
Proof.
intros Tg Fn Hp s r t At Live Tag E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(same u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(same u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Flow)as Before.
match goal with|-P ?z=>exact(same u z eq_refl Before)end.
Qed.
End Handled.
End QbQM.

Module QbQN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbQL QcI QJ Qaf QT QN QcR Qa3 Qg7 Q5p QaF Qak QaG QQ QG Qaa Qab Qbp Qad Qap Qae QavP Qbq QaU QZ QbI QtB Qdk ProtectedGlobal QU.
Open Scope N_scope.

Definition Yg8F:=match Yjk with
|Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq(panLang.Call(Some(None,Some(_,(_,h))))_ _)_))))_)_=>h
|_=>panLang.Skip end.

Definition Yg8G:=map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt"].
Definition Yg8H:=check_name(strlit "ev")(check_name(strlit "ev")(YFd(strlit "ev"))(strlit "ceil32"))(strlit "words_of").
Example deposit_keeps_ev:forallb(fun f=>call_global_check(strlit "ev")(enabled Yg8H)(Ynw f))Yg8G=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg8I {F}(s t:state 64 F)f args p ls rt child r:code s=Yi ->
List.In f Yg8G ->QJ.entry_call s f args p ls rt ->YF s child ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YF t child.
Proof.
intros C Member Enter Active Run;pose proof deposit_keeps_ev as Check;rewrite forallb_forall in Check.
pose proof(YDz s f args p ls rt C Enter)as Eq.
unfold YF;rewrite(YbG _ _(@YbAB F _ _ _(@YbAB F _ _ _(YmP _)))p ltac:(rewrite Eq;apply Check;exact Member)
(set_locals ls(dec_clock s))t r C Run);exact Active.
Qed.

Definition Yg8J:=panLang.Store(Yfn(strlit "ev")120)(Var Global(strlit "evm_empty")).
Definition Yg8K:=panLang.Store(Yfn(strlit "ev")128)(Const(n2w 0)).
Definition Yts f args:prog 64:=panLang.Call(Some(None,None))f args.
Example deposit_handler_shape:Yg8F=
Seq(Yts(strlit "state_restore")[Var Local(strlit "snapshot")])
(Seq(Yts(strlit "refill_frame_state_gas")[])(Seq(Yts(strlit "frame_halt")[Var Local(strlit "err")])
(Seq Yg8J Yg8K))).
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.
Lemma Yg8L {F}(s t:state 64 F)q frame h r:mapped s ->YF s frame ->YH frame ->
YhL s(strlit "evm_empty") ->Yo s h ->alignment.aligned 3 h ->w2n h<=w2n Yz ->
(q=Yg8J \/q=Yg8K) ->evaluate(q,s)=(r,t) ->YaW r ->
table_heap_frame s t h h/\globals t=globals s.
Proof.
intros M Child Fr(empty&Empty)Hp Al Max Kind E Flow.
assert(Norm:r=None).
{ destruct r as[res|];[|reflexivity];destruct res;cbn in Flow;try contradiction;
destruct Kind as[->| ->];unfold Yg8J,Yg8K in E;rewrite evaluate_eqn in E;
cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E. }
subst r;assert(Store:exists off val w,off<=200/\q=panLang.Store(Yfn(strlit "ev")off)val/\eval s val=Some(ValWord w)).
{ destruct Kind as[->| ->];[exists 120, (Var Global(strlit "evm_empty")),empty|exists 128,(Const(n2w 0)),(n2w 0)];repeat split;try lia;assumption. }
destruct Store as(off&val&w&Bound& -> &Read).
destruct(Y8r s t _ _ E)as(_&G&_);split;[|exact G].
destruct(YbH s t _ _ _ _(Ydx s _ frame off Child)Read E)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);constructor;try assumption.
- unfold Yo;now rewrite G.
- exact(conj(N.le_refl _)Max).
- now rewrite G.
- now rewrite G.
- intros a A;apply Keep;apply(heap_away_child frame a Fr);[change(w2n Yz)with scratchStart in Max;lia|exact Bound].
Qed.

Import QNR Qbw Q75 QdP Qag Qac Qao QDT.
Definition YC5:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yg8F))))
(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")].

Import QbQM.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YF s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:YhL start(strlit "evm_empty")).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->
YN q f args ->forall s p ls rt r z,reached root start q s ->P s ->YF s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
Yaf r ->P z.

Lemma Yg8M q f args:List.In f Yg8G ->YN q f args ->
forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg8I s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg8C f).
{ unfold Yg8C;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg8D s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H A I(same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma Yg8N f args:f<>strlit "create_finish" ->List.In f Yg8G ->YdW root start live(Yts f args).
Proof.
intros NotFinish Member;refine(YZr root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YF;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(Yg8M q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[Yts YeR local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma Yg8O q:(q=Yg8J \/q=Yg8K) ->YdW root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg8L s t q child h r Ms Ev Fr(YqJ _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|now rewrite G|exact Ps]|unfold YF;now rewrite G].
Qed.
Theorem Yg8P:forall s r t,reached root start YC5 s ->live s ->Ya s(strlit "msg")message ->
evaluate(YC5,s)=(r,t) ->YaW r ->live t.
Proof.
assert(SameLive:forall s t,Yl t=Yl s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YF(Yl t)child);rewrite E;exact A. }
unfold YC5;apply(Yg8E root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(Yg8M YC5(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbMb.
+apply Yg8N;[discriminate|cbn;tauto].
+apply Yg8N;[discriminate|cbn;tauto].
+apply Yg8N;[discriminate|cbn;tauto].
+apply Yg8O;now left.
+apply Yg8O;now right.
Qed.
End Catch.
End QbQN.

Module QbQO.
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
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce QN5 QBF QjB QRn Qbh Qbi.
Import QbU QQu Qbu ProtectedGlobal Qa3 Qak.
Definition Yg8Q:=List.map strlit["charge_state_gas";"charge_gas";"add_sat"].
Definition Yg8R:list N:=[64;72;184;192].
Example deposit_helpers_checked:
forallb(YbNs(Ydr Yg8Q)Yg8R)Yg8Q=true/\
forallb(preserves_key(strlit "ev")4)Yg8Q=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbQO.

Module QbQP.
Import QbQJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QZ Qap Qae Qbp Qad QJ QQ QG QN QT Qbu QCk Qrq QGY.
Import QbQK QbQN QOt QNR Qbw Qag Qbg QaU QbQO Qab Qaa QbU Qbq QQu ProtectedGlobal Qg7 Qa3 QcR.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qbo Qyg Qwg QaK QaZ QaMu Qbh Q8V QU Qaf Qaw Qay QsP Qpe.
Import extra.
Local Opaque evaluate Yi.
Section Return.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Local Lemma Yg8S(s t:state 64 F)f args:mapped s ->YF s child ->YoY f=true ->
evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->P s ->P t/\YF t child.
Proof.
intros M A Fee Run Ps;destruct(Yc1 s t None f args Run)as(b&ls&rt&v&z&Enter&E&Last&_).
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg8B s z f args b ls rt _ child h M A Fr Fee Enter E Ptr Al Max)as(H&Ac&Ix).
pose proof(Transfer en z h M H Ac Ix(Move s en M eq_refl eq_refl eq_refl Ps))as Pz.
split.
- apply(Move z t(YQ _ _ _ _ E M));[exact(f_equal(@Yy F)Last)|exact(f_equal(@memaddrs _ _)Last)|exact(f_equal(@be _ _)Last)|exact Pz].
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Member:Ydr Yg8Q f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YF;rewrite(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Last:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals z)(strlit "ev")).
rewrite(YyU _ _(proj2 deposit_helpers_checked)f Member vs b ls rt L en z _(proj1 M)E);exact A.
Qed.

Theorem Yg8T(s t:state 64 F)ret:mapped s ->YF s child ->P s ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s YDy c/\Ya c(strlit "n")n/\w2n n<=65536/\
FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\YF c child/\P c/\evaluate(YDy,c)=(Some(panSem.Return ret),last) /\
(P last ->P t).
Proof.
intros M A Ps Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0&z0&Read0&_).
destruct(YcP8 s 120 v0 Read0)as(kid&Kid).
destruct(Yg8A s t kid ret Kid Run)as(n&x&u&_&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Move s x M Same Dx(Qbh.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcQq in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbSq(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:P a)by(exact(Move x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydq q rest a _ _(Ymh q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydq q rest b _ _(Ymh q eq_refl)Fees')as(c&Bank&Install)end.
pose proof(Yg8S a b(strlit "charge_gas")_ Ma Aa eq_refl Reg Pa)as(Pb&Ab).
pose proof(Yg8S b c(strlit "charge_state_gas")_(YQ _ _ _ _ Reg Ma)Ab eq_refl Bank Pb)as(Pc&Ac).
assert(Visit:reached body s YDy c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylt(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylt(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj McSlot(conj Ac(conj Pc(conj Install _))))))).
intro Pl;destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Dl&_&Bl&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
apply(Move last t(YQ _ _ _ _ Install Mc));[exact(eq_sym End)| | |exact Pl].
- rewrite Dt,Dl;exact(eq_sym(proj2 Mc)) || (rewrite(proj2 Mc),(proj2 M);reflexivity).
- rewrite Bt,Bl;exact(eq_sym(Qbh.reached_byte_order _ _ _ _ Visit)).
Qed.
End Return.
End QbQP.

Module QbQQ.
Import Qbu QCk QY QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QZ Qap Qae Qbp Qad QJ QQ QG QN QT Qbu QCk Qrq QGY.
Import QbQK QbQN QOt QNR Qbw Qag Qbg QaU QbQO Qab Qaa QbU Qbq QQu ProtectedGlobal Qg7 Qa3 QcR.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qb8V QU QdP Qao.
Import extra.
Local Opaque evaluate Yi.
Definition Yg8U(child a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w.
Lemma YXE child:YH child ->Yg8U child(child+n2w 112)%w.
Proof.
intros Fr off[<-|[<-|[<-|[<-|[]]]]];intro Eql;apply(f_equal w2n)in Eql;
destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top;
rewrite !Yq in Eql by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Let live(x:state 64 F):=P x/\YF x child.
Local Lemma lift x y:mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B(Px&Ev);split;[exact(Move x y M H D B Px)|unfold YF;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=YeR(arithmetic_read_only(arithmetic_reader 5))YoY p.
Lemma Yg8V(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->
(forall a,Yg8U child a ->memory y a=memory x a) ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaW r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(YZr p x live _ _ p M lift _ _ Check x r z(reached_root _ _)L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(lift s t Ms(Ydk _(YbQ 5)q Test s t res(proj1 Ms)Run)D B Ps).
- intros q f args Fee Here s b ls rt res t At(Ps&Ev)Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg8B s t f args b ls rt res child h Ms Ev Fr Fee Enter Run Ptr Al Max)as(H&A&I).
assert(Cells:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory en a).
{ intros a Away;exact(YgR b en a(proj1 Ms)
(YQ5 s _ _ _ _ _ child a(proj1 Ms)Ev Away Fee Enter)
(_,_) (reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _(proj1 Ms)Enter)res t Run). }
split;[exact(TransferMessage en t h Ms H A I Cells(Move s en Ms eq_refl eq_refl eq_refl Ps))|].
destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
assert(Member:Ydr Yg8Q f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YF;rewrite(YyU _ _(proj2 deposit_helpers_checked)f Member vs b ls rt Look en t res(proj1 Ms)Run);exact Ev.
Qed.
Lemma Yg8W(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->
Yj y child 112=Yj x child 112 ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaW r ->live z.
Proof.
refine(Yg8V _ p);intros x y hp M H A I Cells;apply(TransferMessage x y hp M H A I).
exact(Cells _(YXE child Fr)).
Qed.
Lemma Yg8X p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaW r ->live z.
Proof. apply(Yg8W(fun x y hp M H A I _=>Transfer x y hp M H A I)). Qed.
Local Definition caught(p:prog 64):=forall(s t:state 64 F)err,mapped s ->live s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(YQ _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M(lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(Yg8X p Check s _ u M L Run eq_refl)).
- exact(Next u t err(YQ _ _ _ _ Run M)(Yg8X p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@Y1y F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look(set_locals ls(dec_clock s))z o(proj1 M)B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Bt&_).
assert(Keep:forall u:state 64 F,Yy u=Yy z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M(eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(YQ _ _ _ _ B M).
eapply(Move u);[exact(YQ _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me(Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep(empty_locals z)eq_refl eq_refl eq_refl)).
Qed.
Theorem Yg8Y:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(YbQ 5(strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(Yf3R s t err(proj1 M)E).
Qed.
End Caught.
End QbQQ.

Module QbQR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QOt QbQI QbQP QbQQ QU QcJ QaR QQ QG Qad QJ Qag Qaa QaV Qaf Qao Qbp QaU QT QN Qap Qae Qb8W Qab.
Open Scope N_scope.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yg8Z:=forall site x fin hp len v,
reached(Yh guestFn_create_finish)entry YDy site ->
reached YDy site(Yh guestFn_set_code)x ->
Yo site hp ->Yf3W site x hp ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->lower<=clock fin ->
reg x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->
reg fin/\forall a,watch a ->memory fin a=memory x a.

Theorem Yg8a(last:state 64 F)child r:
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YF entry child ->YH child ->
(forall v,r=Some(panSem.Return v) ->Yg8Z) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Owned Room Before Active ChildPlaced Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(P0:P entry)by(exact(conj Init(fun _ _=>eq_refl))).
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Yg8T P child ChildPlaced Move Heap Transfer entry last ret M Active P0 Run)
as(len&site&done_&Path&Narg&Small&_&_&At&Exec&Close).
apply Close.
destruct(Yg89 site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _
(path_mapped _ _ _ _ M Path)Owned Room Before Narg Small
ltac:(intros x fin hp v Step Code Len Range Ptr Addr Rx Ex;
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Path Step))as T;
rewrite Run,Ex in T;cbn[snd]in T;
exact(Publish ret eq_refl site x fin hp len v Path Step Ptr Addr Code Len Small Range ltac:(lia)Rx Ex))
Exec I(proj1 At))as(R&W).
exact(conj R(fun a K=>eq_trans(W a K)(proj2 At a K))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg8Y P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
End QbQR.
