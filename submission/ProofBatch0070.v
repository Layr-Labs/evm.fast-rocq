From Candidate Require Import ProofBatch0054 ProofBatch0055 ProofBatch0043 ProofBatch0044 ProofBatch0004 ProofBatch0013 ProofBatch0009 ProofBatch0000 ProofBatch0014 ProofBatch0046 ProofBatch0037 ProofBatch0005 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0030 ProofBatch0018 ProofBatch0026 ProofBatch0035 ProofBatch0047 ProofBatch0053 ProofBatch0024 ProofBatch0051 ProofBatch0023 ProofBatch0006 ProofBatch0015 ProofBatch0052 ProofBatch0049 ProofBatch0069 ProofBatch0068 ProofBatch0067 ProofBatch0059 ProofBatch0036 ProofBatch0019 ProofBatch0039 ProofBatch0016 ProofBatch0057 ProofBatch0056 ProofBatch0008 ProofBatch0011 ProofBatch0034 ProofBatch0001 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0058 ProofBatch0027 ProofBatch0045 ProofBatch0061 ProofBatch0041 ProofBatch0028 ProofBatch0065 ProofBatch0025 ProofBatch0007 ProofBatch0003 ProofBatch0063.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaWL.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Lemma YbTp {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
YaV s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->
Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
Y0y s t ->memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
YaV t bs pl rows n bo arr tx log builder.
Proof.
intros bs tx log(h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State H Ht Al Span Gl D B W;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log YH(or_intror(conj eq_refl eq_refl))).
exists next,old,fresh;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite(Gl(strlit "bs")ltac:(cbn;auto 8));exact Bs|split;[rewrite(Gl(strlit "ts")ltac:(cbn;auto 8));exact Ts|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]|exact Block].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in *;lia]|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(Ycoa s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart;apply(W x Earlier).
apply(Apart log YH);left;unfold Ybp;right;right;right;left;right;auto.
Qed.
End QaWL.

Module QbXe.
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
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Import QoD QCd.
Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family YfY)Yv2=true.
Proof. vm_compute;reflexivity. Qed.
Import QaWL QbX.
Theorem Yfji {F}(start s t:state 64 F)bo arr idx w pl rows n builder:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
withdrawal_tables s bo arr idx w ->YaV s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->evaluate(YfY,s)=(None,t) ->YaV t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M Base Site St Group Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:Yf4 s).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(YfY,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(YcW s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(YapD(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other & Pn & Size & Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YbTp s t pl rows n bo arr idx w builder hp next Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(Yavp s t hp Ms Hp Hi Run);lia.
Qed.
End QbXe.

Module QrB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QbX Qas QqY QiI QdJ QasK QgC QgJ Qbm Qb5 Qbn Qbx Qar Qaq Qa4 QdU Qc4 QbM QhA QQ QG QN QT QJ Qaf Qab Qaa Qad Qae Qd4 QU QlH Qsw.
Open Scope N_scope.

Theorem Y9E {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaV t bs pl rows n bo arr tx log builder /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yo in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold Yo in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:Yda(Ybp bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,Yea s hp directory parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len Part a(Lo & End).
destruct(YmL s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yab5 s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(YoN s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl)_ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(YaF6 s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap(Y0Z _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L & R);apply Words;lia].
-- split;[exact Dom|intros a(L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(Yc8Z s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
apply(Yacm s t hp top directory parts parts records zones ceiling index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Content
(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo & End).
destruct(YgU _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
Qed.

Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(YcdQ s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(Y9E s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated & Bound).
exact(conj Updated(YPX t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.

Import QCd Qbs QfE QcA Qao Qdw QoD QbXe QBX Qac Qan Qah Qbo.
Example empty_catalog_globals:
forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family YfY)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YF<=w2n hp ->
evaluate(YfY,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:Yf4 s).
{ exists hp;split;[exact Ptr|unfold YsP;change(w2n hp<=scratchStart)in Limit;
assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)B(YuT start M B)
(YfY,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next & P & _ & _ & Align).
destruct(YcW s t(Some(strlit "a"))(strlit "acct_empty")_ Run)
as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look.
destruct(YapD(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms
ltac:(exists hp;split;[exact Ptr|lia])Body)as(other & Q & Size & Upper).
assert(Q':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Q).
unfold Yo in Q',P;rewrite Q' in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(Yao _ _ C(YfY,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(Yavp s t hp Ms Ptr Limit Run);lia.
Qed.

Theorem Ye1P {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n YF<=w2n bs ->evaluate(YfY,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)
as(top & [Old New Align Span _ _ Domain Byte Keep] & Names).
exact(active_catalog_older_frame s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)Names).
Qed.
End QrB.

Module QZp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qem QbX Qas QrB QbM QzB QDg QiH Qi9 Qaw Qae QVC QQk QNI Qbl Qwt QQ QG QN QT QJ Qaf Qab Qaa Qac Qad QZ QU Qat QY Qbt QaQ QaM QtI Qsi Qapn Qsw Qf0 Qe7 QgJ Qbo QaZ Qnc QEM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Example wrapper_catalog_globals:
forallb(fun k=>forallb(Qah.entry_ok k YbH9)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
End QZp.

Module QaBj.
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

Lemma YcZ3 {F}(s t:state 64 F)packet msg:
code s=Yi ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->
eval s YKa=Some(ValWord(n2w 0)) ->
evaluate(YdI,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post,
reached YdI s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Yl en=Yl s /\Ya en(strlit "msg")msg /\reached YdI s Yku post /\Yl post=Yl mid /\
Ya post(strlit "out")packet /\evaluate(Yku,post)=(Some(panSem.Return(ValWord packet)),t).
Proof.
intros C Out Msg Guard E;rewrite(proj2 Ytt)in E.
set(sel:=If YKa create_branch YII).
assert(Route:evaluate(sel,s)=evaluate(YII,s)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel Yku,s)=(Some(panSem.Return(ValWord packet)),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
destruct(evaluate(YII,s))as[[r|]post]eqn:Call.
{ injection E as -> ->;exfalso;exact(Yih YII eq_refl _ _ _ Call). }
rename E into Results.
destruct(YqM _ _ _ _ _ Call)as(vs & p & ls & rt & value & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycl,One)))
by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
set(post:=set_var(strlit "frame")value(set_locals(locals s)mid))in *.
destruct(YbxU post t _ Results)as(out & frame & Word & Fr).
assert(Ret:value=ValWord frame).
{ unfold post,Ya in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;now injection Fr. }
subst value.
assert(Tick:clock s<>0)
by exact(YE6 _ _ _ _ _ Call).
assert(Left:reached YdI s sel s)
by(unfold sel;rewrite(proj2 Ytt);eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Enter:reached YdI s Ycl en).
{ eapply reached_child;[eapply reached_child;[exact Left|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycl ls rt);exists vs;auto. }
assert(At:reached YdI s Yku post).
{ rewrite(proj2 Ytt);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel Yku s post Route). }
assert(Bind:Ya post(strlit "out")packet).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(Message:Ya en(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Msg;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as LocalShape _;unfold en;rewrite <-LocalShape;reflexivity. }
exists en,mid,frame,post;exact(conj Enter(conj Exec(conj eq_refl(conj Message(conj At(conj eq_refl(conj Bind Results))))))).
Qed.

Theorem YbK8 {F}(s t:state 64 F)msg ptr packet:
code s=Yi ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached Ybe s Yku post /\Yl post=Yl mid /\
Ya post(strlit "out")packet /\evaluate(Yku,post)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last /\Ya en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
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
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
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
End QaBj.

Module QalP.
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
Import Qaq9 QfC Qf1 QbO.
Import QaNi QaOA Q9d Qa8c Qa8d Qa9r QaZT Qa6K Q2m Qti QaL.
Import QarJ QDI Qg7.
Import Ql8 QqR QaF QaP QaJ QcJ Qag.
Lemma YkLL {F} copies tail(s t:state 64 F)out a ret:
Ya s(strlit "out")out ->(forall d src,List.In(d,src)copies ->a<>(out+n2w d)%w) ->
evaluate(copy_fields copies tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\code u=code s /\Ya u(strlit "out")out /\memory u a=memory s a.
Proof.
revert s;induction copies as[|[d src]tl IH];intros s O Away Run.
- exists s;auto.
- destruct(YcM _ _ _ _ _ _ Run)as(v & Write & Next).
destruct(Yuk _ _ _ _ Write)as(x & Read);destruct(Yhm s _ x Read)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ out(n2w d)O)Read Write)as(_ & _ & Keep).
pose proof(proj1(Ybi _ _ _ _ Write))as Loc.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Loc;exact O).
destruct(IH v Ov(fun d src I=>Away d src(or_intror I))Next)as(u & E & C & U & Mem).
exists u;split;[exact E|split;[rewrite C;exact(evaluate_code_invariant _ _ _ _ Write)|split;[exact U|rewrite Mem;exact(Keep a(Away d src(or_introl eq_refl)))]]].
Qed.
Theorem YafY {F}(s t:state 64 F)out a ret:
code s=Yi ->Ya s(strlit "out")out ->
(forall i,i<96 ->a<>(out+n2w i)%w) ->
evaluate(Yku,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C O Away Run;rewrite(proj1 result_shape)in Run.
assert(Safe:forall d src,List.In(d,src)YbOp ->a<>(out+n2w d)%w).
{ intros d src I;apply Away;cbn[YbOp List.In]in I;repeat destruct I as[I|I];try contradiction;injection I as <- <-;lia. }
destruct(YkLL YbOp YcG9 s t out a ret O Safe Run)as(x & E & Cx & Out & Kept).
rewrite(proj1(proj2 result_shape))in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & value & mid & u & _ & Look & Body & Tail & ->).
assert(D:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
assert(Code:code x=Yi)by congruence.
pose proof(Yai _ _ _ _ _ _ _ _ _ Code D Look)as ->.
assert(M:memory mid=memory x).
{ exact(f_equal fst(@Yf6 F(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_frame_state_gas_used)eq_refl
(set_locals ls(dec_clock x))mid _ Code Body)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Oe:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sep:forall i,List.In i[72;16;24;8;80;88] ->a<>(out+n2w i)%w).
{ intros i I;apply Away;repeat destruct I as[<-|I];try contradiction;lia. }
destruct(YaId _ _ _(proj2(proj2 result_shape))entry u _ out _ Oe Sep(or_intror(ex_intro _ ret eq_refl))Tail)as(_ & W).
change(memory u a=memory s a);rewrite W;change(memory mid a=memory s a);now rewrite M.
Qed.
End QalP.

Module Qbwj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qsw QlH Qem QiI QdJ Qc4 QeU QhA QdU QbM Qage QSj Qcb QcP QaA QbX Qas Qar QcV Qa4 Qaq Qad Qbm Qb5 Qbn QaT Qa9 Qbb QaO QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.

Theorem YfAF {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns(packet protected:word64) (size bytes:N):
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Ptr Top Domain Byte DirectoryName IndexName Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct Tables as(h & os & fs & ws & Hw & _ & _ & BsEnd & TxEnd & LowMsg & HighMsg & FirstEnd & _ & _ & B & X & _ & All & _).
unfold Yo in Hw;rewrite Ptr in Hw;injection Hw as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Full:YdC s hp owns(os++fs)).
{ apply(YahB s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(Ypk s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YV r b len ->YA b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg(Lo & End).
destruct(proj1 Full r Mem)as((FloorT & Width & Stride & Contents) & Apart).
pose proof(YgU _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_ & _ & Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:Yne s t bs 80).
{ split;[exact Domain|intros a(L & H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:Yne s t tx 72).
{ split;[exact Domain|intros a(L & H);apply Keep;[lia|left;lia]]. }
destruct(Ybaj s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh
Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,Yea s hp directory parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a(L & H);pose proof(proj1 Reads b len D).
apply Keep;[lia|left;lia]. }
destruct(Ix hp old fresh Ptr Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexReady:Yay t hp item).
{ pose proof Ready as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Yfr s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L & H);pose proof(proj2 Reads item Index Ready b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(YoN s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros top post fresh' H' B' T' G';unfold Yo in H';unfold Yo in Top.
rewrite Top in H';injection H' as <-.
destruct(Ypk t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(Yacm s t hp hp directory parts parts records zones(w2n fence)item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.

Theorem YegC {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Low & High & _).
exact(YfAF s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index
ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End Qbwj.

Module QP4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QhH QeG ProtectedGlobal Qah Qa2 QfF Qel QbF Qap QZ Qbo Qad Qae QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Y8F {F}(s t:state 64 F)child rec ret hp keys:
forallb(fun k=>call_global_check k(preserves_key k 5)Ymd)keys=true ->
(forall k,List.In k YahX ->List.In k keys) ->
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjC s child ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp hp /\
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Check Cover M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run.
destruct(Yc3v s t child rec ret keys Check M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall k,List.In k YahX ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k I;exact(Keys k(Cover k I))).
split;[constructor|exact Keys].
- exact Ptr.
- unfold Yo;rewrite Names by(cbn;tauto);exact Ptr.
- exact Align.
- exact(conj(N.le_refl _)High).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- exact Dom.
- exact Byte.
- intros a Bound;apply Keep;destruct Fr as(_ & Limit & _);change(w2n child+280<=2965299200)in Limit.
change(w2n Yy)with scratchStart in High;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QP4.

Module QbhQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbo QzA QcP QaA Qage QrB QbX Qas QbM Qsw QQ.
Open Scope N_scope.

Theorem YdJ5 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YGD s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(Y9E s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.

Theorem YeOd {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(YdJ5 s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first(w2n fence)owns).
Qed.
End QbhQ.

Module QEJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QhH QP4 QeG QbhQ QcP Qsw QaA QbX Qas QbM Qage Qbo Qad Qap QbF QQ QN QT Qaf QJ ProtectedGlobal Qah Qa2 QfF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YqA:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yae false].
Example handler_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ymd)YqA=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ykok {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjC s child ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(Y8F s t child rec ret hp YqA handler_catalog_keys
ltac:(intros k I;cbn[YahX YqA List.In List.map]in *;tauto)
M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame & Keys).
apply(YeOd s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QEJ.

Module QatL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QalP Ql8 Q9b Qbwj Qaq QcP QaA Qsw Qas QEJ ProtectedGlobal Qah Qa2 Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Example result_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)Yku)YqA=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yhr7 {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->
mapped s ->Ya s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yku,s)=(Some(panSem.Return rv),t) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 5)Yku(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(YafY s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in * by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YdKb s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp
packet 96 protected bytes Tables Ptr Top Align(conj(N.le_refl _)High)_ _ Domain Byte Owned Low End _ _ _ _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ unfold YS;right;lia.
+ unfold YS;right;lia.
+ unfold YS;right;lia.
+ intros a _;exact(Keep a).
- refine(YfAF s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ Owned ltac:(lia)Low End Keep).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
Qed.
End QatL.

Module QBv.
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
Import Qas.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import Qbll QiI QdJ QjG Qc4 QgC Qpv Qxe QxM Qew Qah QzI QmA.
Import QjO QVJ QeU.
Import Qbpb Qem Qbm7 QhA QlH Qsw Qd2 QdU Qcb Qaz.

Theorem Yd5s {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(Ydmb s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(Ypk s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(Ydl7 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)
as(Index' & h & dest & index & OldHp & NewHp & Name & Same & Old & New).
unfold Yo in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YauQ hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(Ya1o hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(Yacm s t hp top directory parts more records zones ceiling index
Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.

Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _).
pose proof(YcdQ s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(Yd5s s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated & Keep).
exact(conj(YPX t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.

Theorem YhpT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->YdC s h owns(os++fs) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\Yv q<>tab /\YV q b len) /\YA b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End QBv.

Module QaLb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QBv QbX Qem Qsw QaA QcP Qgr Qage Qar QcV Qcb Qbm Qb5 Qbn QaT Qa9 Qbb QaO Qas Qaz QY QU QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YdJ6 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=YR bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if block then block_rows++[YaC]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdC s hp owns(old++fresh))
by(eapply YahB;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->YdC s h regular(os++fs) ->
forall item,List.In item(os++fs) ->Yat owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Ypk s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaR t bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ destruct block.
- exact(Ya6V s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Ya6V s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(Yd5s s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End QaLb.

Module QDw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.



Definition query_owned(addr:word 64):=
w2n addr+20<=dimword 64 /\forall a,Yct addr 20 a ->exists b len,owns b len /\YA b len a.




Definition Ysl ceiling(s:state 64 F):=
YaR s bs tx msg fence first owns /\
YfN s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma YDc ceiling(s t:state 64 F):
Yl t=Yl s ->Ysl ceiling s ->Ysl ceiling t.
Proof.
intros Frame(Tables & C);split.
- change(YaR(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(Yzl s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.







Theorem YjZy ceiling(s t:state 64 F)addr:
mapped s ->Ysl ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->Ysl ceiling t.
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(YDc ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YdJ6 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yv item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(YDc ceiling fin t Exit(conj Warm Final)).
Qed.





Theorem YjZt ceiling(s t:state 64 F)addr ret:
mapped s ->Ysl ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ysl ceiling t.
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(YDc ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YdJ6 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaC(Yv item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(YDc ceiling fin t Exit(conj Warm Final)).
Qed.





End CatalogMessageMarks.
End QDw.

Module QaeL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj QatL Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC Qage QaA QrB Qsw QDw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Theorem Ygv9 {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg /\table_heap_frame s en packet stop /\
YaR en bs tx msg fence first(Yag owns packet stop) /\
YfN en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaR mid bs tx msg fence first(Yag owns packet stop) ->
YfN mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR t bs tx msg fence first(Yag owns packet stop) /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YbK8 s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(Y9E s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a)Keys))as Retained.
pose proof(YaKa s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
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
End QaeL.

Module QMv.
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
Import Qas.
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9 QbX.
Import Qeb QeB.
Import Qaq Qdc QhW Qcb QaLI QjS Qmu Qbg QbM.
Import QF3 Qc4 QeU QhA QjO QasK QlC Qem Qd2 QdU QgC Qpv QmA QzI Qaw2.
Theorem YaBg {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YGz s bs pl rows n bo arr ->
YcF s hp0 directory parts records zones ->
Y0K s hp0 bs parts records zones ->
Yvr directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->
Ycr parts records zones bs 80 ->
Ycr parts records zones cell 8 ->
Ycr parts records zones keybuf 64 ->
Ycr parts records zones(YE bs)52 ->
exists tx log,Yo s tx /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf /\w2n arr+128<=w2n keybuf /\w2n keybuf+64<=w2n tx /\
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp & log & buf & old & r & H & J & Buf & Align & Arr & Fit & Bl & Gr & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
Dir LayoutFloor HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as <-.
destruct(YtK start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & Bg & Dom & Byte & Cells).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YaJQ t hp stop tx_rows(Yaa hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh & Slots & Layout).
pose proof(Ybn8 s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(YbYM s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.

destruct(Yf1l start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)
as(last & _ & _ & _ & FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yo in Last,Q;rewrite Q in Last;injection Last as <-.
set(more:=YoK parts hp stop).
assert(Progress:YoA hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->Ycr more records zones b len).
{ intros b len Min Max;pose proof Dir as(_ & _ & _ & Bound & _ & Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p & cap & P & L & R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:YaV t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(Ydc0 s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
exists stop,more,records,zones;split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+ exact(YboO s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+ intros b len Seg.
destruct(Y8k t stop fresh _ q Layout New)as(hq & Start & _ & Rq).
pose proof(Ytb t hq q Rq b len Seg)as Low.
pose proof(Yc1 t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_ & End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(YVE hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(YVE hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(YVE hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(YVE hp parts records zones more records zones(YE bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yo in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(Yt9 t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yt9 t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+ rewrite(Yao _ _(proj1 fresh_keeps_index_global) (_,s)(YN _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+ split;[exact Width|split;[exact Order|split]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(YgU s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold YA in Cell;apply Cells;lia.
* split.
2:{ exact(conj Scratch(YboO s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(Y8k t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(Yc1 t hq q b len Rq Sq);pose proof(Yc1 s hp r c k Ready Seg);right;lia.
Qed.
End QMv.

Module Qn0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb7 QMv Qem Qc1 QbX Qas Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaW QbN Qad QaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YRh(system:bool):prog 64:=
if system then Yh guestFn_process_unchecked_system_transaction else Yar.
Definition YdF(system:bool):prog 64:=
match YRh system with Seq _ tail=>tail|_=>Skip end.
Example checked_transaction_fresh_prefix system:
YRh system=Seq Qc1.fresh_tx_call(YdF system).
Proof. destruct system;reflexivity. Qed.

Theorem YczB {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start(YRh system)s ->
evaluate(YRh system,s)=(Some(panSem.Return rv),t) ->
YbO s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(YRh system)s(YdF system)mid /\
evaluate(Qc1.fresh_tx_call,s)=(None,mid) /\
evaluate(YdF system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
YbO mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
YaV mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaB Qc1.fresh_tx_call(YdF system)s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YaBh start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(YaBg start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf)))))))))).
Qed.

Theorem Ye16 {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start(YRh system)s ->
evaluate(YRh system,s)=(Some(panSem.Return rv),t) ->
YbO s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
reached(YRh system)s(YdF system)mid /\
evaluate(Qc1.fresh_tx_call,s)=(None,mid) /\
evaluate(YdF system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
YbO mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
YaV mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
destruct(YczB start s t system lower bo arr pl rows n bs cell rv M B U P Cut At Run C CellOrder)
as(w_mid & w_tx & w_log & w_keybuf & w_directory & w_floor & _ & Result).
exists w_mid,w_tx,w_log,w_keybuf,w_directory,w_floor;exact Result.
Qed.
End Qn0.

Module QC5.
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

Definition Y44(block:bool):prog 64:=
YC3(if block then BlockRead else TransactionRead)(Var Local(strlit "addr"))(Const(n2w 1)).



Theorem YfAk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y44 block,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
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
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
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
destruct(Yba7 en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(YhpT en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.

Theorem YfAl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y44 block,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(YfAk s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables & Final & Keep).
split;[exact Tables|split;[exact Final|]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybp;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QC5.

Module QAp.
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
Lemma YGX {F}(s t:state 64 F):Yl t=Yl s ->active_catalog s ->active_catalog t.
Proof.
intros Frame(Group & Catalog);split.
- change(YaV(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := YGX.





Theorem Yhwi {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map(Tables & Catalog)SeenX Addr Mark.
destruct(YfAl x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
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





Theorem YjXu input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yhwi s t addr rv observe Preserve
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
End QAp.

Module QE9.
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

Theorem YjXl input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(YjXu bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z & SeenZ).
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
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.


End ActiveAccountLookup.
End QE9.

Module Qkb.
Import Base.
Import panLang.
Import panSem.
Import QJ QaM Qbu QN Qao.
Section Prefix.
Variable mark:prog 64->bool.
Definition Yckv p q:=p=q \/ q=before_mark mark p.
Lemma Yeml {F} p q(s t:state 64 F)a:Yckv p q ->child_run q s a t ->
exists b,child_run p s b t /\Yckv b a.
Proof.
intros[->| ->]Step;[exists a;split;[exact Step|left;reflexivity]|].
destruct p;cbn[before_mark]in Step;
match type of Step with context[if ?cond then _ else _]=>destruct cond eqn:Test end;
try solve[inversion Step];try solve[exists a;split;[exact Step|left;reflexivity]].
all:inversion Step;subst;try first[
eexists;split;[eapply dec_run;eassumption || reflexivity|right;reflexivity]|
eexists;split;[apply seq_left_run|left;reflexivity]|
eexists;split;[eapply seq_right_run;eassumption|right;reflexivity]|
eexists;split;[eapply bound_run;eassumption|left;reflexivity]|
eexists;split;[eapply continuation_run;eassumption || reflexivity|right;reflexivity]].

Qed.
Lemma Yila p q f args:Yckv p q ->YJ q f args ->YJ p f args.
Proof.
intros[->| ->]Call;[exact Call|];destruct p;cbn[before_mark]in Call;
match type of Call with context[if ?cond then _ else _]=>destruct cond end;exact Call || contradiction.
Qed.
Theorem YgN {F} root(start s:state 64 F)p u q f args:
reached root start p s ->reached(before_mark mark p)s q u ->YJ q f args ->
exists site,reached root start site u /\YJ site f args.
Proof.
intros Orig R.
assert(Images:exists site,reached root start site u /\Yckv site q).
{ induction R as[|a v b t At(site & Path & Rel)Step].
- exists p;split;[exact Orig|right;reflexivity].
- destruct(Yeml _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
destruct Images as(site & Path & Rel);intro Call;exists site;split;[exact Path|exact(Yila _ _ _ _ Rel Call)].
Qed.
End Prefix.
End Qkb.

Module Qm8.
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
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Lemma YoV input ctxt s0 k out p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out p s ->installed_key_address s.
Proof.
intros D start Out Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(Yc9 Yd6 _ _ _ _ C Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & Sk).
pose proof(Yn _ _ _ _ _ _ Tail Site)as Full.
pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keys & _).
exists bs;split.
- rewrite(proj2(Yam _ _(proj1 Qrw.block_pointer_after_init)_ _ _ _ Cs
(proj2 Qrw.block_pointer_after_init)Full));exact B.
- rewrite(proj2(Yam _ _ Keys _ _ _ _ Cs Stable Full));exact Sk.
Qed.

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

Theorem YdJA input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Yrq s ->
active_catalog s ->evaluate(Yrq,s)=(Some(panSem.Return rv),t) ->active_catalog t /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start Out Site(Group & Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(YoV input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(Ybcn s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _).
split.
2:{ intros a Low Early;exact(YbBP s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycr parts records zones b n ->Ycr more records zones b n).
{ intros b n((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YPY in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.

Theorem YjXq input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Yrq s ->
active_catalog s ->evaluate(Yrq,s)=(Some(panSem.Return rv),t) ->active_catalog t.
Proof.
intros D start Out Site Catalog Run.
exact(proj1(YdJA input ctxt s0 k out s t rv D Out Site Catalog Run)).
Qed.

Theorem YbLj input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(YjXl bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid & SeenMid).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(YdJA input ctxt s0 k out code_entry post v D Out
(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

Theorem Yb5h input ctxt s0 k out s t addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Run Time.
exact(proj1(YbLj input ctxt s0 k out s t addr lower rv(fun _=>True)
D Out Site C Bound Front Lo Near Addr U P(fun _ _ _ H=>H)I(fun _ _ _ _ _ _ _ H=>H)Run Time)).
Qed.
End ExternalCode.
End Qm8.

Module Qbdb.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import QjX Qc1 QhW Qmu Qbn Qad Qai Qd4 QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Ya4w {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock s ->YGz s bs pl rows n bo arr ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run a Low Early.
destruct(YtK start s t lower M B At U P Time Run)as(base & H & _ & _ & _ & _ & Keep).
destruct I as(hp & log & buf & items & r & H' & _ & _ & _ & _ & _ & _ & _ & _ & Ranges & _).
assert(Top:w2n bs+80<=w2n hp)
by(exact(proj2(proj2(Ranges bs 80(or_introl(conj eq_refl eq_refl)))))).
unfold Yo in H,H';rewrite H in H';injection H' as <-.
exact(Keep a Low ltac:(lia)).
Qed.
End Qbdb.

Module Qbdc.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qaby QhV QpR Qa8 Qcs QfN QfW Qad Qae Qip Qcp Qah ProtectedGlobal QU Qai Qaj Qau Qac Qaa QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem Ybaf input ctxt s0 k sys s t hp target lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
reached body sys after_block_read s ->Ya sys(strlit "target")target ->
Yo s hp ->w2n target+8<=w2n hp ->w2n hp<=w2n Yy ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t target=memory s target.
Proof.
intros D start Sys At Target Hp Fit Top U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y4T start sys target M(Yad _ _ _ D)Sys Target)
as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(YN _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite <-(YlG _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals s)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)body sys after_block_read s Cs ltac:(vm_compute;reflexivity)At)),
(proj2(Yam _ _(proj1 nibble_key_checked)YBU post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib. }
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
apply(YjH s t target rv(YN _ _(proj1 M)_ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib target lower rv D Root Hp Top Fit N Nlo Sp U P Run Time).
Qed.
End Qbdc.

Module Qrk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qpr QbvY QaWH QpX Qpo QpR QiO Qcs QhV Qan Qac Qew Qa8 Qa6 Qaz Qah QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YfcM.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Example system_builder_key_checked:keeps_key Ybz YgW body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YTZ {F}(s t:state 64 F)p:
code s=Yi ->reached body s p t ->
FLOOKUP(globals t)Ybz=FLOOKUP(globals s)Ybz.
Proof.
intros C At.
exact(proj2(Yam _ _(proj1 builder_key_checks)_ _ _ _ C system_builder_key_checked At)).
Qed.










Record system_builder_geometry {F}(s:state 64 F)(bs tx arr buf:word 64)(floor:N):Prop:={
system_builder_key: FLOOKUP(globals s)Ybz=Some(ValWord buf);
system_builder_storage_key: Yah bs tx;
system_builder_storage_key_bound: w2n(YE bs)+64<=w2n arr+128;
system_builder_buffer_order: w2n arr+128<=w2n buf;
system_builder_buffer_alignment: aligned 3 buf;
system_builder_buffer_bound: w2n buf+64<=w2n tx;
system_builder_floor: w2n arr+128<=floor
}.
End Qrk.

Module Qbep.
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

Theorem YkRg input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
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
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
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
End Qbep.

Module Qabs.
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

Example system_constructor_catalog_globals:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YdS2 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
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
destruct(YkRg input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & JournalName & Ready & Ext & Exit & Cl & _ &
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
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.

Theorem YkRo input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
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
destruct(YdS2 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_wrapper & w_last & w_msg & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_wrapper,w_last,w_msg,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qabs.

Module QbaR.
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
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Theorem YczA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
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
destruct(YdS2 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & JournalName &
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
destruct(Ygv9 wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(Yzl call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)R)
as(process & mid & frame & top & Process & Body & Name & Prefix & Reservation & Pc & Finish).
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
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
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

Theorem YkRk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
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
destruct(YczA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_process & w_mid & w_frame & w_msg & w_te & w_wrapper & w_returned & w_before & w_last & w_packet & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End QbaR.

Module Qbwk.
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
Import Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA.
Import QcP.
Import QmM Qk2 Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import Qmy Qaq QzM Qfy Qck Qb5 QbC.


Theorem YdUd {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->
exists hp r,Yo s hp /\w2n hp<=w2n Yy /\Yv r=tab /\Ybb s hp r /\
Yat owns r /\forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros owns(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Member Slot.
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
destruct(proj1 Group r R)as(Ready & Sep).
exists hp,r;repeat first[assumption|split|congruence].
Qed.
End Qbwk.

Module Qa9s.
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
Import QbW Qa9 Qbwk.
Import Q9m Qsi Qab Qaw QMu Qbt QtI Qf0 Qnc Qbo Qr1 Qbl.
Import QjN.
Import QalP Ql8.
Definition Yj0W {F}(s:state 64 F)bs bo out address:=
forall hp r,Yo s hp ->YnP s hp bo out bs r ->Yv r=address ->
forall b n,YD7 bs r b n ->YS b n out 96.
End Qa9s.

Module QaDL.
Import Qbo Qae QZ.
Import Qad.
Import QOk.
Import Base Classical.
Import words alignment.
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
Definition Ya6L:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts"].
Example opening_catalog_names_kept:forallb opening_group_key Ya6L=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QbA Qafu Qkj Qalr QaA QcK.
Import Qau Qmc Qj4 Qaw QA5 QjN Qe4 Qa1P Qa9s.
Lemma Yc2E input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last /\Yl t=Yl last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp /\(forall key,List.In key Ya6L ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/ i=160 ->exists tab,Yj s msg i=Word tab /\w2n tab+88<=scratchStart) ->Yc8 after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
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
destruct(Y3W input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link & Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(Yn _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YX9 e mid _ Body)as Spent.
pose proof(Y3X start e(lower+1)M(Yad _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YFR e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & ScratchHi & _).
pose proof(proj1(YamZ e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycl s YnZ b)in Steps.
assert(Keys:forall key,List.In key Ya6L ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbD key _(Ybw key 10)YfI Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YGQ _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold Y8;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Ya6K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.
Lemma YcGO input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaV s bs pl rows n bo arr tx log builder ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\YaV after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\(forall key,List.In key Ya6L ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,YcR s bs pl rows n bo arr tx log builder msg fence first ->Yc8 after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp & old & fresh & H & Al & Hi & _).
destruct(Yc2E input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)
as(after & last & At & Ev & Cut & Exit & Cur & Names & Layout & Packet & Link & Keep & Fr & Keys & Handles).
assert(Env:Yg4 after msg te).
{ destruct Fields as(Sized & OrderEnv & Cell & Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Cell|rewrite Yq by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y3n s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yb3J s bs tx msg fence first _ Warm)]].
Qed.
End QaDL.

Module Qa0X.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaDL Qem Q4B QbhQ QcP Qage QbX Qas QrB Qsw QaI QZ QaA Qad Qbo Qkj Qfc Qre QdE QmN Qft QaQ QCy QbM Qai QaB Qac QU QY Qaj QN QT QJ Qaf QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YgGT input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaR s bs tx msg fence first owns ->
YfK s msg bs ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame /\Ya after(strlit "msg")msg /\
opened_child_layout after frame /\Ylw after frame /\Yj after frame 112=panSem.Word msg /\
Yg4 after msg te /\Yc8 after frame msg /\YfK after msg bs /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR after bs tx msg fence first owns /\
YfN after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(Yaj s msg 152 first ->Yaj after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YzY s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YcGO input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(YNe s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(YYP s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Keys;cbn;tauto).
pose proof(YdJ5 s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yaj s msg 152 first ->Yaj after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.

Theorem YaQt input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaR s bs tx msg fence first owns ->
YfK s msg bs ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame /\Ya after(strlit "msg")msg /\
opened_child_layout after frame /\Ylw after frame /\Yj after frame 112=panSem.Word msg /\
Yg4 after msg te /\Yc8 after frame msg /\YfK after msg bs /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR after bs tx msg fence first owns /\
YfN after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(Yaj s msg 152 first ->Yaj after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YgGT input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after & last & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);intros a Bound;apply Keep;lia.
Qed.
End Qa0X.

Module Qbm8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qem QbhQ QDw QcP Qage QbM QbX Qas QrB Qsw QaI QAp QaA Qbo Qkj Qfc QmN QfU Qjn Qft QaQ QCy QFx Qwd Qbq QsJ QhJ Qa2 QdH Qb1 QaE Qag QNI Qbl Qad QY QN QT QJ Qaf QQ QG Qab Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YcDf {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yc8 s child msg ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
YAL false s s t(ValWord child) \/
exists raised dispatch ended val finish,
(reached Yax s YaF dispatch /\
evaluate(YaF,dispatch)=(Ydq raised val,ended) /\Yl finish=Yl ended /\
YAL raised s finish t(ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yj dispatch child 112=Word msg /\
YfK dispatch msg bs /\Yc8 dispatch child msg /\
YaV dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR dispatch bs tx msg fence first owns /\
YfN dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(Yaj s msg 152 first ->Yaj dispatch msg 152 first) /\
YD finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached Yax s preparation s /\
reached preparation s YaX depth /\Yx depth=Yx s /\
reached YaX depth YaF dispatch /\Yl dispatch=Yl depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M(Rec & Ev & _)Link(Size & Gap & Env & Zero)Inputs Handle Cover Warm C Run.
destruct(YaWq s t(ValWord child)(proj1 M)Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)];[now left|right].
pose proof(Yn _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
destruct(YO5 raised depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof Warm as(hp & old & fresh & warm & Ptr & Align & Hi & _).
assert(Top:Yo depth hp)by(unfold Yo;now rewrite Globals).
pose proof(YbN _ _ _ _ Depth)as Domain.
pose proof(QNI.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(YdJ5 s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(Yae false))Globals))as Kept.
destruct(@YDc F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE & Bound).
pose proof(YnF dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:YfK dispatch msg bs).
{ change(YfK(Yl dispatch)msg bs);rewrite Frame;change(YfK depth msg bs).
unfold YfK,Yj in *;now rewrite Mem. }
assert(WarmHandle:Yc8 dispatch child msg).
{ change(Yc8(Yl dispatch)child msg);rewrite Frame;change(Yc8 depth child msg).
unfold Yc8,Yj in *;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:Yj dispatch child 112=Word msg)by(change(Yj(Yl dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:Yaj s msg 152 first ->Yaj dispatch msg 152 first).
{ intros Slot;change(Yaj(Yl dispatch)msg 152 first);rewrite Frame.
change(Yaj depth msg 152 first).
destruct Slot as[D F'];split;[now rewrite Domain|unfold Yj in *;now rewrite Mem]. }
assert(ChildFinish:YD finish child).
{ unfold YD.
rewrite(YbD _ _(@Yms F _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ed. }
assert(DepthSlots:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite <-Globals;apply(Yaq1 depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(Yn _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End Qbm8.

Module Qbpc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qem QbhQ QDw QcP Qage QbM QbX Qas QrB Qsw QaI QAp QaA Qbo Qkj Qfc QmN QfU Qjn Qft QaQ QCy QFx Qwd Qbq QsJ QhJ Qa2 QdH Qb1 QaE Qag QNI Qbl Qad QY QN QT QJ Qaf QQ QG Qab Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm8.
Theorem Ylt6 {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yc8 s child msg ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
YAL false s s t(ValWord child) \/
exists raised dispatch ended val finish,
reached Yax s YaF dispatch /\
evaluate(YaF,dispatch)=(Ydq raised val,ended) /\Yl finish=Yl ended /\
YAL raised s finish t(ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yj dispatch child 112=Word msg /\
YfK dispatch msg bs /\Yc8 dispatch child msg /\
YaV dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR dispatch bs tx msg fence first owns /\
YfN dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(Yaj s msg 152 first ->Yaj dispatch msg 152 first) /\
YD finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached Yax s preparation s /\
reached preparation s YaX depth /\Yx depth=Yx s /\
reached YaX depth YaF dispatch /\Yl dispatch=Yl depth).
Proof.
intros M Layout Link Empty Inputs Handle Cover Warm Catalog Run.
destruct(YcDf s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
M Layout Link Empty Inputs Handle Cover Warm Catalog Run)as[Skip|(raised & dispatch & ended & val & finish & Facts & Outcome)].
- now left.
- right;exists raised,dispatch,ended,val,finish;exact Facts.
Qed.
End Qbpc.

Module QaFf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QDw QaA Qas QdV Qaz QBj Qcp Qip QaB QaW Qac Qa0 QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,Yl t=Yl s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F)addr rv:
mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm(AtFrame u m Frame U)Ticket Key Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me(AtFrame z en Entry Zt)Ticket Ae Record)as Ft.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.




Theorem YjZD ceiling(s t:state 64 F)addr rv:
mapped s ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YjZy bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(YjZt bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
s t addr rv).
Qed.

End OwnedAccountLookup.
End QaFf.

Module QbJs.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qrc QqY Qem Qsw QlH QdU QdJ Qc4 QeU QhA QbM QbX Qas Qar Qaq Qa4 Qad Qae Qcs QfN QfW Qcp QAn Qnn Qan Qaj Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qah.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yc6u input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n YF<=w2n bs ->w2n bs<=floor ->
YfN en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YfN last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,Yea en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len Piece.
pose proof(Yun en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YaMO input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(YaTM input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjH en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yea en hp directory parts records zones b len ->
forall a,YA b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(YmL en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
assert(SameName:FLOOKUP(globals last)(Yae false)=FLOOKUP(globals en)(Yae false)).
{ exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)Code
(proj2 witness_preserves_index)_ _ Run). }
apply(Yacm en last hp top directory parts parts records zones ceiling item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo & End).
pose proof(YgU _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QbJs.

Module QbNL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDw QaFf QbJs QaA Qage QM5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qcp QsQ QbR Qaj Qan Qcs Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem YltW input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
refine(YjZD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm & Catalog)End Ct.
pose proof(YnF en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(YaCL input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yc6u input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End QbNL.

Module QbGb.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbNL QDw QrB QoD Qe4 QBX Qau Qem QaA QzA Qbo Qage Qas QbX Qaz QbR Qaj Qan QbN Qac Qgh Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem Yfc4 input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(YltW input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t(eq_trans Exit(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YnF b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(YGD b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Y9E b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End QbGb.

Module QaHW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QC5 Qsw QBv QbX Qar Qas Qii Qaz Qf8 Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qad QbT Qaq QdV QlY QaI Qac QY QU QN QT QJ Qaf QQ QG.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YhV6 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let addr:=YE bs in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,owns b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(Yzl s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Yba7 en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(Yd5s en fin bs pl rows n bo arr tx log buf cell directory floor
false row(Yv item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final & _).
split.
- change(YaV(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(Yzl fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End QaHW.

Module QbCL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q78 Qm8 QaHW Qpv QbCI QeU Qem QlH Qsw QdJ Qc4 QhA QbM Qd2 Qf8 QbX Qas Qaz Qbx Qa4 Qar Qaq Qbc Qad QqA QbR Qaj Qag QN QT QJ Qaf QU QQ QG Qab Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yd8n {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let key:=YE bs in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n key)52 ->
YaV t bs pl rows n bo arr tx log builder /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,Yea s hp directory parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a(L & H).
pose proof(YA7 s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y2C s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(Ydl6 s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YegH s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YbPH s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item & Name & _ & Order & Ready & _).
refine(Yacm s t hp hp directory parts parts records zones ceiling item
Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo & Hi);pose proof(Yc1 s hp item b len Ready Seg)as(L & H).
apply Around;right;lia.
Qed.

Theorem YeNN input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)s ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(YoV input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yaaq s t(YE bs)rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(Yd8n s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yd8n s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(YhV6 u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked & Done).
pose proof(YP _ _ _ _ Mark Mu)as Mm.
exact(Yd8n mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End QbCL.

Module Qa8f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbGb QDw QbCL Qsw QPB Qem QaA Qa6 QVo QfU Qage Qas Qaz QbR Qaj Qan Qe4 Qgh Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).

Theorem YbzX input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,Ykd dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(Yfc4 input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YeNN input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(YafK input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(Yzl post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qa8f.

Module QaO6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qm8 QAp Qem QbX Qas QCy Q57 QfU Qjn QMt Qm7 Qir Qap QaI Qbq QbR Qan Qaz QY Qac QaB Qai QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QPB Qa8f QDw Qage Qsw QZ QkV Qkj QiN Qy7 Qce Qah QcP Qa6 Qb5 Qbl QfS QbT Qaq Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Definition YvJ:=local_tail YFX.

Theorem Yltc input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
exists post last YHB,
reached YaF s YvJ post /\
evaluate(YvJ,post)=(Ydq raised rv,last) /\Yl t=Yl last /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj post msg 152 first /\Yc8 post child msg /\
YaR post bs tx msg fence first owns.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq raised rv,end_))in R.
destruct(YEp raised YaF s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,Yct ptr 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YfN ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yzl s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YbzX input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(Yzl ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(YbN _ _ _ _ Next).
+ unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- split;[|exact FinalTables].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QaO6.

Module QbSq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaTG QU9 QrB QbX Qsw Qem Qas Qap QZ QaX Qad Qae QQ QG QN QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Ye1N {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:
mapped s ->YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(Yaah fee,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(Y9E s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbSq.

Module QbSr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcqT Q7j QcP QaA Qbb Qbn Qar QaT Qbm Qa9 Qfv Qa4 Qaq Qad Qae QaI QU9 Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YcdA {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->
YaR s bs tx msg fence first owns ->
evaluate(delegated_warm,s)=(None,t) ->
exists hp old fresh warm,Yo s hp /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
YdC s hp owns((old++fresh)++warm) /\
List.NoDup(map Yv((old++fresh)++warm)) /\
forall peer b len a,List.In peer((old++fresh)++warm) ->Yv peer<>tab ->
YV peer b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G Run.
destruct(YbSl s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
destruct G as(hp & old & fresh & warm & Ptr & A & Limit & Bs & Tx & Msg & Top & End
& Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds).
destruct(Ybg _ _ _ _ _ Warm(or_introl eq_refl))as(pre & item & post & Found & Row).
pose proof Row as((_ & Field) & Width & Stride).
change(Yj s msg 152=Word(Yv item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:Yay setter hp item).
{ change(Yay(Yl setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(Yl setter));rewrite Input;exact M. }
assert(P:Yo setter hp).
{ change(Yo(Yl setter)hp);rewrite Input;exact Ptr. }
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact Block|split;[exact Tr|split;[exact Warm|split;[exact Group|split;[exact Unique|]]]]]].
intros peer b len a InPeer Diff Segment Cell.
pose proof(proj1(proj1 Group peer InPeer))as ReadyPeer.
pose proof ReadyPeer as(Floor & W & Str & Contents).
destruct(YgU _ _ _ _ _ _ Contents Floor Str b len Segment)as(Low & Length & High).
assert(Away:forall c bytes,YV item c bytes ->YS b len c bytes).
{ intros c bytes Chosen.
exact(proj2 Group item peer InItem InPeer ltac:(congruence)b len c bytes Segment Chosen). }
change(memory(Yl t)a=memory(Yl s)a);rewrite Output,<-Input.
exact(YcUH setter last hp item key(n2w 1)rv b len R Ms P Limit
ltac:(now rewrite <-Addr)Key V Low Length High Away SetRun a Cell).
Qed.
End QbSr.

Module QbNM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7j Qbc4 QbSr Qage QcP QaA QbX Qas Qem Qc4 QiI QdJ QhA QlH Qsw QeU QdU QjO QSj Qcb Qa9 Qbb Qbn QaT Qb5 Qbm Qar Qa4 QbT Qaq Qad Qae QaI QU9 QhU Qq3 QdK QaS Qah QbM Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yd4x f := bool_decide(f=strlit "warm_address") || setter_family f.
Example warm_catalog_globals_checked:
forallb(fun k=>forallb(Qah.entry_ok k Yd4x)(functions guestAst) &&
keeps_key k Yd4x delegated_warm)
[strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfh3 {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
ceiling<=w2n tab ->
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=YR bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(YbSm s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(YbSl s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaG(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YF6(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(Yao _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,YA b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(Ydet s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YcdA s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold Yo in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:YaV s bs pl rows n bo arr tx log builder)
by(exact(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:YdC s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Ypk s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yv r<>tab).
{ destruct(Ybg _ _ _ _ _ Warm(or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(Yj s msg 152=Word(Yv selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yv pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yv(old++fresh)++map Yv pre)
(map Yv post)(Yv selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold Yo in H;rewrite Hp in H;injection H as <-.
destruct(Ybaj s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,Yea s hp directory segments records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(YmL s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1 Reads b len D);lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:Yay t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yfr s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YgU _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2 Reads item Index Ready b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(YoN s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros high post fresh' H' B' T' G';unfold Yo in H';unfold Yo in Top.
rewrite Top in H';injection H' as <-.
destruct(Ypk t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(Yacm s t hp top directory segments segments records zones ceiling item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QbNM.

Module Qb2D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA3 QbSq QbNM Qsw QrB QaA QcP Qage Qas Qap QaI QU9 QsF Qem Qad QbT Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Theorem YiLU {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 first ->Yaj copied msg 152 first ->
YaR copied bs tx msg fence first owns ->
YfN copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
YfN warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(YnF copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(YbGV copied last child first key bs tx msg fence first owns
(fun s=>YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
(fun s=>YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
exact(proj2(Y9E copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge Before.
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(Ye1N s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write Before.
exact(proj2(Yfh3 s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qb2D.

Module Qa8g.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QaO6 Qem QbX Qas QrB Qsw QaI QZ Qkj Qap Qbq QbM QKy Q9N QU9 QaoK Qayj Qawj QbC Qjn Qarl QsF Qbc Qac Qaa QJ Qaf QQ QG QN QT Qb2D QcP QbT QaA QY Qad Qae QNI Qbl QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Definition YbqB {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached YvJ s Ye3 gate /\Yl t=Yl ended /\
Ya gate(strlit "msg")msg /\Yaj gate msg 152 first /\
YaR gate bs tx msg fence first owns /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\
((raised=false /\YaAF gate ended gate false rv /\
YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached Ye3 gate Yj8 copied /\
evaluate(Yj8,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last /\Ya copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
YaR copied bs tx msg fence first(Yag owns key stop) /\
YaV copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj copied msg 152 first /\Yc8 copied child msg /\YaAF gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\
Yl last=Yl fin /\Ya warmed(strlit "daddr")key /\
YaR warmed bs tx msg fence first(Yag owns key stop) /\
YfN warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).

Theorem YfQw {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->YG child ->Yc8 s child msg ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yaj s msg 152 first ->
YaR s bs tx msg fence first owns ->
evaluate(YvJ,s)=(Ydq raised rv,t) ->
YbqB s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YbqB.
change(evaluate(YauX,s)=(Ydq raised rv,t))in Run.
assert(Guard:exists gate ended,reached YauX s Ye3 gate /\
Ya gate(strlit "msg")msg /\Yl gate=Yl s /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply YaVh|eapply YJx];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaV(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(Yzl s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yaj gate msg 152 first).
{ change(Yaj(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Yc8 gate child msg).
{ change(Yc8(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaR gate bs tx msg fence first owns)
by(change(YaR(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]].
destruct(YG6 gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(YbN _ _ _ _ At)as Domain.
pose proof(QNI.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Y9E gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc & Cc).
assert(FirstCopied:Yaj copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKy gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yaj copied child 168 first).
{ split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YiLU copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrT hp stop owns Al Room).
Qed.
End Qa8g.

Module QbNN.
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
Import Qa8f QDw Qsw Qarl QaoK QAg QU9 QsF QaA QbC Qas QcP QbT Qaz QfU Qa6 QbR Qaj QaW QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

Theorem Yior input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yag base key stop in
Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\
evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\clock fin=clock last /\
Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrT key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(YbzX input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
exact(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QbNN.

Module QbGc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbwj Qsw QbM QawZ QaEW QaJ9 Qarl QfU Qb1 Qap QZ QU9 QYN Qah ProtectedGlobal Qa2 QY QcP QaA Qas Qbl Qad Qae Qac Qai QaB QaL Qab QN QT QJ Qaf QQ QG Qaa QU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yae false].
Example delegated_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 0)YnU)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 6)Yfn)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdJ child.
Hypothesis Fr:YG child.
Hypothesis Link:Yj en child 112=Word msg.

Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached YaF en p s ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k depth)p(Check k In)s t _(YN _ _(proj1 M)_ _ At)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(YegC s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.

Theorem Yem9(s t:state 64 F):
reached YaF en YnU s ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(YnU,s)=(None,t) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(YaGz en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem Yetn(start s t:state 64 F)lower rv:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaF en ->
reached YaF en Yfn s ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YbGU start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YRT start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QbGc.

Module QbfU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa8g QbNN QbGc QaO6 Qsw Q4B QYN QDw Qayj Qawj Qarl QU9 Qb1 Qap Qbq QfU Qjn QaA QcP QbC Qas Qa6 Qaz QbR Qaj Qau QY Qan Qai QaB QaW Qac Qab QN QT QJ Qaf QQ QG Qaa QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem YjPg input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch YvJ post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
YG child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaF,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YbqB post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
YaR ended bs tx msg fence first base /\
YfN ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaN _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaF dispatch Yfn s ->
YaR s bs tx msg fence first base ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),last) ->
YaR ended bs tx msg fence first base /\
YfN ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intros s At Tables Catalog Final.
destruct(Yetn dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split.
- change(YaR(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(Yzl last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before). }
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaN _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yior input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & Tables & Code).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yag base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yem9 dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval].
+ change(YaR(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YzY tail bs tx msg fence first owns base Cover AfterTables).
+ exact(Yzl tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QbfU.

Module QbfV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QFx QW8 QbhQ QcP QbM Qsw QaA QbX Qas Qage QaE Qbo Qad Qft QaQ QNI Qag Qaa Qac Qbl QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YdNb {F}(after finish final:state 64 F)child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YAL false after finish final(ValWord child) ->
YD finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->
YaR finish bs tx msg fence first owns ->
YfN finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
YfN launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish.
Proof.
intros Cover(launch & At & Data & Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbN _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QNI.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Top:Yo launch hp)by(unfold Yo;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(YeOd finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(Yae false))Names))as(Warm & Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YD;now rewrite Names|]]].
exact(conj Warm(conj Before Mem)).
Qed.
End QbfV.

Module Qblm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qa8g Qbeg Q4B QsF Qsw QrB QaA QbX Qas QcP Qage Qad Qae QG Qab QQ QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YfVf {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YbqB s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate & ended & Here & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaR(Yl t)bs tx msg fence first owns).
rewrite Exit;exact(Yc3y gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yj8,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(YbM0 copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & ws & Ptr & Al & High & _).
assert(Top:Yo last h)by(unfold Yo;rewrite Globals;exact Ptr).
pose proof(proj2(Y9E copied last h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(Yzl last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End Qblm.

Module QaGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qit QdE QaE QaCC Qam Qak QaJ QaF QaL QaB Qav Qre QJ Qaf Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:
YG child ->Ylw s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->Ylw t child.
Proof.
intros Fr(sp & fp & X & Y & Bound & Al & Safe)A V Sep Run.
destruct(YbE _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold Yj in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QaGt QaHn QcP Qae Qad Qab QMu Qa2 Qel.
Lemma heap_away_child child a:YG child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L & Bound & _)Low i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma YdQJ {F}(s t:state 64 F)child a:
mapped s ->YG child ->YD s child ->w2n a<scratchStart ->evaluate(Ybxm,s)=(None,t) ->
locals t=locals s /\YD t child /\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in *.
destruct(YBw en child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L0).
destruct(YBw en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(YD mid child);unfold YD;rewrite(YbD _ _(Ybw _ 0)_ Check en mid _(proj1 M)Body);exact Ev|].
apply(Ycyn en mid child left spill v Ev L0 S Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma Yew9 {F}(s t:state 64 F)child err a:
mapped s ->YG child ->YD s child ->Ya s(strlit "perr")err ->w2n a<scratchStart ->
evaluate(Ybsf,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(YBw en child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L0).
destruct(YBw en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent & S).
apply(Ycon en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YaAj {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->YG child ->YD s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
w2n a<scratchStart ->a<>(msg+n2w 48)%w ->evaluate(Yw7,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfl(strlit "ev")200)(Const(n2w 0)))(Seq Ybxm(Seq Ybsf YaoQ))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(Ybi _ _ _ _ First)as(Lu & Gu),(Ybi _ _ _ _ Second)as(Ly & Gy).
assert(Eu:YD u child)by(unfold YD;rewrite Gu;exact Ev).
assert(Ey:YD y child)by(unfold YD;rewrite Gy;exact Eu).
destruct(YbE _ _ _ _ _ _(Ybc s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_ & _ & Wu).
destruct(YbE _ _ _ _ _ _(Ydy u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_ & _ & Wy).
pose proof(YP _ _ _ _ First M)as Mu;pose proof(YP _ _ _ _ Second Mu)as My.
destruct(YdQJ y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(Yew9 z last child err a(YP _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YaGb YaoQ last a(proj1(YP _ _ _ _ Halt(YP _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YaoQ eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply(heap_away_child child a Fr Low);lia].
Qed.
End QaGv.

Module QaoM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qit QdE QaE QaCC Qam Qak QaJ QaF QaL QaB Qav Qre QJ Qaf Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:
YG child ->Ylw s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->Ylw t child.
Proof.
intros Fr(sp & fp & X & Y & Bound & Al & Safe)A V Sep Run.
destruct(YbE _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold Yj in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QaGt QaHn QcP Qae Qad Qab QMu Qa2 Qel.
Import QaGv Qac QdH QaCC QaJH Qak6 QAE Qai Qjm QzA.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yw7)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfDO {F}(s t:state 64 F)child bs tx msg fence first owns bank err rv:
mapped s ->YG child ->YD s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
owns fence(w2n first-w2n fence) ->YaR s bs tx msg fence first owns ->evaluate(Yw7,s)=(Some(panSem.Return rv),t) ->
YaR t bs tx msg fence first owns.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbD k _(Ybw k 4)Yw7 Checks s t _(proj1 M)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Ygo3 s t bs tx msg fence first owns hp hp[48]_ Reg G H _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- intros i[<-|[]];lia.
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- intros a Bound Away;exact(YaAj s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48(or_introl eq_refl))Run).
Qed.
Theorem YeIK {F}(start h t:state 64 F)lower child bs tx msg fence first owns rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
owns fence(w2n first-w2n fence) ->YaR h bs tx msg fence first owns ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->YaR t bs tx msg fence first owns.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Ycop start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(Yahu h t _ Run)as(err & Err).
destruct(Yaea h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaB journal_call Yw7 h t _ eq_refl End)as(u & Call & Rest).
destruct(Ycdd h u(proj1 Mh)Snap Call)as(Frame & Names).
assert(Gu:YaR u bs tx msg fence first owns)by(change(YaR(Yl u)bs tx msg fence first owns);now rewrite Frame).
apply(YfDO u t child bs tx msg fence first owns bank err rv(YP _ _ _ _ Call Mh)Fr);try assumption.
- change(YD(Yl u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
Qed.
End QaoM.

Module QaMQ.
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

Theorem Ybhe {F}(start h t:state 64 F)lower child msg rv keys:
forallb(fun k=>call_global_check k(preserves_key k 4)Yw7)keys=true ->
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
(forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Ycop start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(Yahu h t _ Run)as(err & Err).
destruct(Yaea h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaB journal_call Yw7 h t _ eq_refl End)as(u & Call & Rest).
destruct(Ycdd h u(proj1 Mh)Snap Call)as(Frame & Names).
pose proof(YP _ _ _ _ Call Mh)as Mu.
split.
- intros k I;rewrite forallb_forall in Check.
rewrite(YbD k _(Ybw k 4)Yw7(Check k I)u t _(proj1 Mu)Rest).
now rewrite(f_equal(@globals _ _)Frame:globals u=globals h).
- assert(Evu:YD u child)by(change(YD(Yl u)child);now rewrite Frame).
assert(Msgu:Ya u(strlit "msg")msg)by(unfold Ya;now rewrite Names).
assert(Banku:Ya u(strlit "prep_reservoir")bank)by(unfold Ya;now rewrite Names).
assert(Erru:Ya u(strlit "perr")err)by(unfold Ya;now rewrite Names).
intros a Older Away;rewrite(YaAj u t child msg bank err rv a Mu Fr Evu Msgu Banku Erru Older Away Rest).
now rewrite(f_equal(@memory _ _)Frame:memory u=memory h).
Qed.
End QaMQ.

Module Qbln.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaoM QaMQ Qbwj Qsw QrB QaA QbX Qas QbM Qai QaE QaCC QdH QAE Qae Qad Qap QZ QcP Qa2 ProtectedGlobal Qah QU QG QQ Qab QN QT Qaf QJ Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Definition YfDE:=[strlit "heap_ptr";strlit "bal_accounts";Yae false].
Example cleanup_checks_catalog:forallb(fun k=>call_global_check k(preserves_key k 4)Yw7)YfDE=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgnM {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
YaR h bs tx msg fence first owns ->
YfN h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeIK start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(Ybhe start h t lower child msg rv YfDE cleanup_checks_catalog
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YegC h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left))_).
intros a Older Away;apply Words.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbln.

Module Qbza.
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
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbJ QU5 QaBj Qbk Qcg QJp Qax.
Import QJY QbB.
Local Definition outside_incorporation:=outside_names(strlit "process_unchecked_system_transaction"::YFD).
Local Lemma Yd3y {F} mark p(sys s t:state 64 F):
forallb(YaE mark outside_incorporation)(functions guestAst)=true ->
forallb(YaE(fun q=>negb(separated mark outside_incorporation q))(outside_names YFD))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside_incorporation q))(outside_names YFD)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_incorporation q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark outside_incorporation q)) (outside_names YFD)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_incorporation p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YaBa mark outside_incorporation Closed root sys p s
(YUO mark outside_incorporation Closed root sys p s C Safe A Live)Hit C p t
(YUO mark outside_incorporation Closed root sys p t C Safe B Live)Hit)).
Qed.
Example incorporate_once_checks:
forallb(YaE YH7 outside_incorporation)(functions guestAst)=true /\
forallb(YaE(fun q=>negb(separated YH7 outside_incorporation q))(outside_names YFD))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated YH7 outside_incorporation q))(outside_names YFD)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfcR input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv before packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys YeX before ->Ya before(strlit "out")packet ->
w2n arr+128<=w2n packet /\w2n bs+80<=w2n packet.
Proof.
intros D start Out Site U P Cut Run S CellFit Seen Held.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YkRo input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet0 & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YbK8 wrapper returned msg ptr packet0(proj1 Mw)Message Region Field Lo R)
as(proc & mid & child & post & ended & stop & _ & _ & _ & _ & _ & _ & _ & _ & MsgEnd & _).
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct incorporate_once_checks as(One & Two & Three).
pose proof(Yd3y YH7 YeX sys _ before One Two Three eq_refl
(YN _ _(proj1 M)_ _ At)Next Seen)as <-.
unfold Ya in Held;rewrite YaS in Held;injection Held as <-.
destruct Warm as(h & os & fs & ws & _ & _ & _ & BsEnd & TxEnd & Fence & _).
lia.
Qed.
End Qbza.

Module QbtU.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QG Qdm Qb2 Qbk.
Import QJY QOd Qgq.
Import Qdy Qir Qdb.
Import Qbza QU5.
Import QaQ.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yfag(p:prog 64):=match p with
| Seq(If _(Raise k _)panLang.Skip)(Seq panLang.Skip(Dec _ _ _(Dec _ _ _(DecCall _ _ f _ _))))=>
bool_decide(k=strlit "EvmErr") &&bool_decide(f=strlit "frame_open")
|_=>false end.
Local Abbreviation bad:=(fun p=>negb(separated Yfag YZV p)).
Example process_entry_unique_checks:
forallb(YaE Yfag YZV)(functions guestAst)=true /\
forallb(YaE bad(outside_names YFD))(functions guestAst)=true /\
excludes_site bad(outside_names YFD)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YblL {F}(s x y:state 64 F):
code s=Yi ->reached body s Ycl x ->reached body s Ycl y ->x=y.
Proof.
destruct process_entry_unique_checks as(Closed & Scopes & Body).
exact(YfgC Yfag Ycl s x y Closed Scopes Body eq_refl).
Qed.
End QbtU.

Module QbCM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbtU QmN Qan Qa6 QaW.
Definition YcC9 {F}(sys:state 64 F)lower bs pl rows n bo arr cell(protect:word 64->Prop):Prop:=
forall after last frame msg te tx log buf directory floor fence first target owns,
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached body sys Yax after ->evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->Ya sys(strlit "target")target ->Yj after msg 24=Word target ->
w2n YF<=w2n bs ->Yah bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->Yj after frame 112=panSem.Word msg ->Yg4 after msg te ->
Yaj after msg 152 first ->Yc8 after frame msg ->YfK after msg bs ->
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YaR after bs tx msg fence first owns ->
YfN after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory after a.

Theorem Yfc8 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(protect:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
YcC9 sys lower bs pl rows n bo arr cell protect ->
forall en end_ frame msg,reached body sys Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),end_) ->Ya en(strlit "msg")msg ->
forall a,protect a ->w2n a+8<=w2n msg ->memory end_ a=memory en a.
Proof.
intros D start Out Site U P Cut Run S CellFit Preserve en end_ frame message Enter Call Arg a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YkRk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YgGT input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaN _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(en=process)by(exact(YblL sys en process(proj1(path_mapped _ _ _ _ Mo Site))Enter Body));subst en.
rewrite Call in Process;injection Process as <- <-.
unfold Ya in Name;rewrite Arg in Name;injection Name as <-.
change(memory(Yl end_)a=memory process a);rewrite MidFrame.
change(memory tailfin a=memory process a).
rewrite(Preserve after tailfin frame message te tx log buf directory floor fence first target owns Cover
(Yn _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa Ca a Protected Low).
apply BeforeBlock;exact Low.
Qed.
End QbCM.

Module Qcht.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbtU QmN Qan Qa6 QaW.
Import QbCM Qap QaMQ QaE QAE QdH Qae.
Theorem YfcD input ctxt s0 k sys lower bs pl rows n bo arr cell(protect:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall s t child,reached body sys prepared s ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,protect a ->memory t a=memory s a) ->
(forall raised s t val child msg tx log buf directory floor fence first target owns,
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached body sys YaF s ->evaluate(YaF,s)=(Ydq raised val,t) ->lower<=clock t ->
Ya sys(strlit "target")target ->Yj s msg 24=Word target ->YG child ->YD s child ->
Yaj s msg 152 first ->Yf0 s(child+n2w 168)%w ->Yj s child 112=Word msg ->YfK s msg bs ->Yc8 s child msg ->
Yah bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a) ->
YcC9 sys lower bs pl rows n bo arr cell protect.
Proof.
intros D start Sys U P Prepared Dispatch s t child msg te tx log buf directory floor fence first target owns Cover At Run Time Target TargetWord Sponge Order Floor BufLo BufFit Child Msg Layout Link Empty First Handle Inputs Group Tables Catalog a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as From.
pose proof(path_mapped _ _ _ _ M From)as Ms.
assert(Normal:forall finish,YAL false s finish t(ValWord child) ->
YD finish child ->memory finish a=memory s a ->memory t a=memory s a).
{ intros finish(post & Site & Equal & Ready)Ev Same.
assert(Active:YD post child)by(unfold YD;rewrite(f_equal snd Equal:globals post=globals finish);exact Ev).
rewrite(Prepared post t child(Yn _ _ _ _ _ _ At Site)Active Ready Time a Protected),
(f_equal(fun pair=>fst pair a)Equal:memory post a=memory finish a);exact Same. }
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Ylt6 s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ms Layout Link Empty Inputs Handle Cover Tables Catalog Run)
as[Skip|(raised & dispatch & ended & val & finish & Enter & Eval & End & Journal & Ev & Slot & Recip & HandleD & Gr & Warm & Scans & Leaf & Active & Stable & depth & Prep & Depth & Same & DepthDispatch & Frame)].
- exact(Normal s Skip(proj1(proj2 Layout))eq_refl).
- assert(Dmem:memory dispatch=memory s).
{ change(memory(Yl dispatch)=memory s);rewrite Frame;exact(f_equal fst Same). }
pose proof(YaN _ _ _ _ Enter)as Limit;rewrite Run,Eval in Limit;cbn[snd]in Limit.
assert(Tgt:Yj dispatch msg 24=Word target)by(unfold Yj;rewrite Dmem;exact TargetWord).
assert(SlotOrder:Yf0 dispatch(child+n2w 168)%w).
{ apply(Yue start s depth dispatch lower child _ M
(Yad _ _ _ D)Un Pn(Yn _ _ _ _ _ _ From Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout Depth Same DepthDispatch).
destruct(YsU child(proj1 Layout))as(High & _);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Dispatch raised dispatch ended val child msg tx log buf directory floor fence first target owns Cover
(Yn _ _ _ _ _ _ At Enter)Eval ltac:(lia)Target Tgt(proj1 Layout)Ev(Leaf First)SlotOrder Slot Recip HandleD Order Floor BufLo BufFit Warm Scans a Protected Low)as Kept.
assert(Fin:memory finish a=memory s a).
{ change(memory(Yl finish)a=memory s a);rewrite End;change(memory ended a=memory s a);now rewrite Kept,Dmem. }
destruct raised;[|exact(Normal finish Journal Active Fin)].
destruct Journal as(h & last & Visit & HF & EvalH & Tail & Names & Snap).
pose proof(YaN _ _ _ _ Visit)as HTime;rewrite Run,EvalH in HTime;cbn[snd]in HTime.
pose proof(evaluate_clock _ _ _ _ EvalH)as StartH.
assert(Ah:YD h child)by(change(YD(Yl h)child);now rewrite HF).
assert(Mh:Ya h(strlit "msg")msg)by(unfold Ya;now rewrite Names).
destruct(Ybhe start h last lower child msg(ValWord child) []eq_refl M(Yad _ _ _ D)Un Pn
(Yn _ _ _ _ _ _ From Visit)ltac:(lia) (proj1 Layout)Ah Mh(Snap Stable)EvalH)as(_ & Words).
pose proof Tables as(hp & os & fs & ws & _ & _ & High & _ & _ & _ & Room & Fit & _).
change(w2n hp<=scratchStart)in High.
change(memory(Yl t)a=memory s a);rewrite Tail;change(memory last a=memory s a).
rewrite(Words a ltac:(lia)ltac:(intros E;subst a;rewrite Yq in Low by(pose proof(w2n_lt hp);lia);lia)).
change(memory(Yl h)a=memory s a);rewrite HF;exact Fin.
Qed.
End Qcht.

Module QcrW.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QG Qdm Qb2 Qbk.
Import QJY QOd Qgq.
Definition YfVl(p:prog 64):=match p with
| Seq(Call _ f _)_=>bool_decide(f=strlit "execute_block") |_=>false end.
Definition YdJT:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example execute_suffix_unique_check:
forallb(YaE YfVl YdJT)(functions guestAst)=true /\
YeS(fun p=>negb(separated YfVl YdJT p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhlK {F}(start s t:state 64 F):
code start=Yi ->reached QG.entry_call start Yzu s ->
reached QG.entry_call start Yzu t ->s=t.
Proof.
intros C A B;destruct execute_suffix_unique_check as[Closed Static].
exact(YaeN _ _ Closed QG.entry_call start Yzu s t C Static eq_refl A B).
Qed.
End QcrW.

Module QcrX.
Import QaW Qac Qbd Qc2.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QcqM QbJd QcJ QdB QaC QaX Qa33 QeC QbR QaYA Qgv QaM QY.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:
Ya entry(strlit "si")si ->YcdS entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->
w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached Yjd entry(Yh guestFn_process_unchecked_system_transaction)sys ->
exists s rows n,reached Yjd entry Yaq s /\reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys /\
Yl s=Yl entry /\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj & rows & n & Rslot & Nslot & Rlow & End)Bs Gap Size Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v |- _=>
destruct(Yhm _ _ _ Read)as(w & ->);destruct(YJV _ _ _ _ Read)as(x & X & W);
unfold Ya in X;rewrite Si in X;injection X as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
destruct(Ya5 _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yav;[discriminate|apply YaS]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qfd Qaz.
Import QcgV QcrW.
Theorem Yjdt input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya sys(strlit "target")target ->exists s hdr pl rows n bs,w2n target+16<=w2n pl /\reached QG.entry_call start Yaq s /\reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys /\
YaG(w2n hdr)(globals s) /\Ycw s hdr /\w2n bs<=w2n hdr /\withdrawal_inputs s pl rows n bs /\w2n(YE bs)+64<=w2n hdr /\YrC s bs.
Proof.
intros D start Sys Cut Prior Saved Target.
destruct(YeAG input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & Floor & T & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
destruct(Yhfv input ctxt s0 k sys lower target D Sys Target Cut Prior Saved)
as(s' & si' & unused_pl & unused_bs & unused_hp & _ & _ & Visit' & _ & Slot & Front' & Bound & _).
assert(s'=s)by(exact(YhlK start s' s(evaluate_decls_functions _ guestAst s0 D)Visit' Visit));subst s'.
unfold Ya in Slot;rewrite Si in Slot;injection Slot as <-.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YoP YamO)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yjd entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out & rows & n & R & Rsys & Eq & W).
exists out,hdr,pl,rows,n,bs;split;[lia|];split;[exact(Yn _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(YrC(Yl out)bs);rewrite Eq;exact Group]]]]]]].
+ change(YaG(w2n hdr)(globals(Yl out)));rewrite Eq;exact Floor.
+ change(Ycw(Yl out)hdr);rewrite Eq;exact T.
- pose proof(YaT _ _(proj1 header_excludes_system)YamO _ _ sys(Ye5 _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QcrX.

Module QcrY.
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
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QbWG QbJb QbR Qg9 QJF QcL Qai Qw7 QjC QnT Qjm.
Import QcqN Qbef QeC.
Import QO4 Qdr QaDg QAb QZ Qae Qas7 QaI.
Import alignment.
Import Qhl.


Import Qfd Qaz.
Import QcrX.
Theorem Yjcy input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya sys(strlit "target")target ->exists t hdr bo hp fp sp pl rows n bs,w2n target+16<=w2n pl /\reached QG.entry_call start YrY t /\reached YrY t(Yh guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\YaL t hp fp sp /\YbK hp fp sp /\Ycw t hdr /\w2n bs<=w2n hdr /\withdrawal_inputs t pl rows n bs /\Yaj t bo 64(n2w 0) /\w2n(YE bs)+64<=w2n hdr /\YrC t bs.
Proof.
intros D start Sys Cut Prior Saved Target;destruct(Yjdt input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s & hdr & pl & rows & n & bs & Earlier & At & R2 & Floor & T & Below & W & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[exact(Yad _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq YtI(Seq YpV YrY))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YtI _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpV _ _ sys(Ye5 _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtI,_)=(None,_),B:evaluate(YpV,_)=(None,_) |- _=>destruct(Ya5c _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
pose proof(YeNT _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(Ya5g _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yaa bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtI,s)=(None,?allocated),Clear:evaluate(YpV,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(YdJM allocated t bo(proj1(YP _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yaj t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y5E;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:YrC t bs).
{ apply(Yant s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End QcrY.

Module Qbpd.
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
Import Qfd Qaz.
Import QcrY.
Theorem Ygat input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya sys(strlit "target")target ->exists b hdr bo arr pl rows n bs,w2n target+16<=w2n pl /\reached QG.entry_call start YaW b /\reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\YL0 b hdr bo /\w2n bo+88<=w2n arr /\YnG b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs /\w2n(YE bs)+64<=w2n hdr /\YrC b bs /\YTn b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved Target;destruct(Yjcy input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s & hdr & bo & hp & fp & sp & pl & rows & n & bs & Earlier & At & From & Bo & Low & Room & P & O & Tab & Below & W & Zero & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YL0 s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:YnG s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YdM5 s sys bo Ms F0 From)as(u & First & Ru & Fu).
destruct(YdN3 u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v & arr & Second & Rv & Gap & Fv).
pose proof(Yn _ _ _ _ _ _ First Second)as Both.
destruct(YdRN v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb & Third & Rb & Fb).
pose proof(Yn _ _ _ _ _ _ Both Third)as ReachB.
destruct(Yb6L _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(Yb4L s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:YrC b bs).
{ apply(Yant s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(YdUg s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)Prior Saved Full ltac:(pose proof(YaH _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>pose proof(YbOA _ _ hdr bo Mb A Kept H)as Layout;pose proof(YbOz _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(YaZp _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder & lo & Limit & Pt & Bt & Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YTn ?st _=>set(post:=st)in * end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(Yb4L b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:YrC post bs)by(apply(Yant b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qbpd.

Module Qa1Q.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qaby QhV QpR Qa8 Qcs QfN QfW Qad Qae Qip Qcp Qah ProtectedGlobal QU Qai Qaj Qau Qac Qaa QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qbpd Qlz Qb2 QeC Qan.
Theorem YaEF input ctxt s0 k b sys p s pl target lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start body sys ->Ya sys(strlit "target")target ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached body sys p s ->exists nib,FLOOKUP(globals s)YaD=Some(ValWord nib) /\
w2n nib+64<=w2n target /\w2n YF<=w2n target /\w2n target+16<=w2n pl.
Proof.
intros D start Beacon Local Root T Cut U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ygat input ctxt s0 k sys lower target D Root Cut U P T)
as(b' & hdr & bo & arr & pl' & rows & n & bs & Earlier & Visit & _ & _ & _ & _ & (Pl & _) & _).
assert(b'=b)by(exact(YfZ start b' b(proj1 M)Visit Beacon));subst b'.
unfold Ya in Pl;rewrite Local in Pl;injection Pl as <-.
destruct(Y4T start sys target M(Yad _ _ _ D)Root T)
as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(YN _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yi)by(rewrite <-(YlG _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)),
(proj2(Yam _ _(proj1 nibble_key_checked)YBU post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.
End Qa1Q.

Module Q67.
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
Import Qbn.
Import Qmu Qbwg QjS Qbx QbM.
Import alignment.
Import QhW QlC Qc4 QdU Qd2 Qaz Qan.

Theorem YetQ input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first bo arr pl rows n bs,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\
Yl first=Yl b /\(first=sys \/Y0G Yk9 b YqL first sys) /\
YEB first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\
YGz first bs pl rows n bo arr /\
exists hp directory parts buf,
YcF first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
Yvr directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
Y0K first hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)bs 80 /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)buf 64 /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52 /\
forall cell,w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
Ycr parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(YajB input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(YmH input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ybwg b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_ & _ & _ & _ & Rlow & Rhi & _);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & After & _).
pose proof(YgFS first bs pl rows n bo arr ltac:(lia)ltac:(lia)Builder Prepared)as Indexed.
destruct(YgFK first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front & directory & last & buf & Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
exists front,directory,(Q1P.Y3d directory last front),buf;exact Catalog.
Qed.
End Q67.

Module QZk.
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
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Lemma YfXZ {F}(s:state 64 F)bs rows members spec:
List.Forall2(YaP s bs)rows members ->List.In spec rows ->
exists r,List.In r members /\YaP s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item & I & R);exists item;split;[now right|exact R].
Qed.
Theorem Yd8u {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp:
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yo s hp ->
w2n YF<=w2n bs ->
(forall b k,journal_output_regions(YE bs)log bo arr b k ->YS b k bs 80) ->
exists tab,Yxu s hp bs tab(journal_output_regions(YE bs)log bo arr).
Proof.
intros(top & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & B & _ & Bl & Tr & Unique & Gr & Bounds)Hp Floor Sep.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(YfXZ s bs _ _ YaC Bl(ltac:(apply in_or_app;right;now left)))
as(r & In & Slot & Width & Stride).
change(Yas r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(Ready & Apart).
assert(Shape:r=YlX(Yv r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YV r(Yv r)88)by(left;auto).
pose proof(proj2(Yc1 s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yv r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yv r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YS in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YF)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yv r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Yd8V s hp(Yv r)(table_arrays_at r)).
- now rewrite <-Shape.
- rewrite <-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.
End QZk.

Module QbGd.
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
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Theorem Ye9k {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf parts records zones:
Yo s hp ->
Yla s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)parts records zones ->
Yp3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones ->
Y0K s hp bs parts records zones.
Proof.
intros Hp(old & fresh & B & T & G & Sep)Index.
destruct(Index hp old fresh Hp B T G)as(r & Key & _ & _ & Ready & _ & _ & Safe).
split.
- intros items Bind All.
assert(E:items=old).
{ apply(Yt9 s hp hp bs _ items old Bind B All).
intros x In;exact(proj1(proj1 G x(in_or_app _ _ _(or_introl In)))). }
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
- intros q K Q;rewrite Key in K;injection K as Eq.
assert(r=q)by(exact(Ya6 s hp hp r q(YaO s hp r Ready)
(YaO s hp q Q)Eq));now subst.
Qed.

Theorem Yg11 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
YazS s pl rows n bs ->(exists idx,YEB s bo arr idx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
w2n arr+128<=floor ->w2n(YE bs)+64<=w2n arr+128 ->
YbO s bo arr pl rows n bs cell.
Proof.
intros(hp & old & fresh & H & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & G & Bounds)
(top & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Payload Journal Log Buf Al Lo End Before KeyEnd.
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H in H';injection H' as <-.
destruct(Ix hp old fresh H Bl Tr G)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+ split.
* intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(Q & Sep).
split;[exact Q|intros b k p m R S;exact(Sep b k p m(or_introl R)S)].
* intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+ split;[rewrite map_app in Unique;exact(NoDup_app_remove_r _ _ Unique)|split;[intros b k R;exact(Bounds b k(or_introl R))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer & In & Segment)]]Piece.
* exact(Apart b len p bytes(or_introl Prefix)Piece).
* pose proof(proj2(Yc1 s hp r p bytes Ready Piece));right;lia.
* apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+ exact(Ye9k s hp bs pl rows n bo arr tx log buf parts records zones H Snap Ix).
+ destruct Regions as(B & _ & Cell & K & S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj B(conj Cell(conj K S))))))).
Qed.
End QbGd.

Module QfG.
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
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import Qby.
Import QZk QbGd Qrk.
Import Qrw QgF Qba QJ Qac QbJ QaS Qad Qbl.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YgB(pl bo a:word 64):Prop :=
List.In a[(pl+n2w 48)%w;(pl+n2w 56)%w;(bo+n2w 56)%w;(bo+n2w 64)%w].
Lemma YAc bs pl rows n log bo arr builder tx a:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->YgB pl bo a ->
exists b len,Ybp bs pl rows n log bo arr builder tx b len /\YA b len a.
Proof.
intros P B[<-|[<-|[<-|[<-|[]]]]].
all: first[exists pl,64;split;[right;left;auto|unfold YA;rewrite Yq by lia;lia]
|exists bo,72;split;[right;right;right;left;left;right;left;auto|unfold YA;rewrite Yq by lia;lia]].
Qed.
Lemma YclG {F}(s t:state 64 F)bs pl rows n log bo arr builder tx:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->
(forall b len a,Ybp bs pl rows n log bo arr builder tx b len ->
YA b len a ->memory t a=memory s a) ->
forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros P B Keep a Cell;destruct(YAc bs pl rows n log bo arr builder tx a P B Cell)as(b & len & R & Own).
exact(Keep b len a R Own).
Qed.
End QfG.

Module QbNO.
Import Base Classical.
Import words.
Import QfG QZ.
Open Scope N_scope.

Lemma Yds6(pl bs scratch bo:word 64):
w2n pl+64<=w2n bs ->w2n bs<=w2n scratch ->w2n scratch+52<=w2n bo ->
w2n bo+72<=dimword 64 ->forall a,YgB pl bo a ->
w2n pl<=w2n a /\ (w2n a+8<=w2n scratch \/ w2n scratch+52<=w2n a).
Proof.
intros P B S E a[<-|[<-|[<-|[<-|[]]]]];
rewrite Yq by lia;lia.
Qed.
End QbNO.

Module QF4.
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
Import Qbm Qb5 Qbn Qaq.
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
Local Abbreviation AtFrame := (QAp.YGX bs pl rows count bo arr tx log buf cell directory floor).
Theorem Yhwk {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall b len a,Yda(Ybp bs pl rows count log bo arr builder tx)tx b len ->YA b len a ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map(Tables & Catalog)SeenX Addr Mark.
destruct(YfAk x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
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

Theorem YjXw input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall b len a,Yda(Ybp bs pl rows count log bo arr builder tx)tx b len ->YA b len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yhwk s t addr rv observe Preserve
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
End QF4.

Module QF5.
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
Import Qbm Qb5 Qbn Qaq.
Import QF4.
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

Theorem YjXn input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall base len a,Yda(Ybp bs pl rows count log bo arr builder tx)tx base len ->YA base len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(YjXw bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z & SeenZ).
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
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _ & _ & _ & _ & _ & _ & Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R[Low HighWord];destruct(Range _ _ R)as(Bottom & _ & Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ActiveAccountLookup.
End QF5.

Module QFA.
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
Import Qbn Qaq.
Import QF5 Qm8.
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

Theorem YjXr input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Yrq s ->
active_catalog s ->evaluate(Yrq,s)=(Some(panSem.Return rv),t) ->active_catalog t /\
(forall base len a,Ybp bs pl rows count log bo arr builder tx base len ->YA base len a ->
(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->memory t a=memory s a).
Proof.
intros D start Out Site(Group & Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(YoV input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(Ybcn s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _).
split.
2:{ intros base len a Region Own Apart;exact(Ydgv s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia)ltac:(lia)Run base len Region Own Apart). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycr parts records zones b n ->Ycr more records zones b n).
{ intros b n((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YPY in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.

Theorem Ycub input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,(forall base len a,Ybp bs pl rows count log bo arr builder tx base len ->YA base len a ->
(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _ _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(YjXn bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P(fun x y Keep=>Preserve x y(fun base len a R W _=>Keep base len a(or_introl R)W)) (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid & SeenMid).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(YjXr input ctxt s0 k out code_entry post v D Out
(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ExternalCode.
End QFA.

Module QbSs.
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

Import Qa1Q QfG QbNO QFA Qck QeC Qbn Qaq Qb5 Qaz Qby Qad QZ Qb2 QfW QfN Qcs.
Import QaN.
Theorem YfV1 input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->
YbO sys bo arr pl rows n bs cell ->
YaV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,YgB pl bo a ->memory last a=memory en a.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaH _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YaEF input ctxt s0 k b sys ext_body en pl target lower D Beacon Local Root T Time U P Visit)
as(nib0 & N0 & Nlow & Sponge & PlLow).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(Yds6 pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)a Field)as(Above & Apart).
destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base & len & R & W).
refine(proj2(Ycub bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)
Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group & _)TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len(or_introl R))as(_ & _ & Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
destruct(YaEF input ctxt s0 k b sys _ v pl target lower D Beacon Local Root T Time U P AtW)
as(nib & Nib & NibLow & Sp & _).
pose proof(Yn _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YA in W;lia).
refine(eq_trans _ Seen).
apply(YjH v z a ret(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End QbSs.

Module QcEM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qm8 QAp Qem QbX Qas QCy Q57 QfU Qjn QMt Qm7 Qir Qap QaI Qbq QbR Qan Qaz QY Qac QaB Qai QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QPB Qa8f QDw Qage Qsw QZ QkV Qkj QiN Qy7 Qce Qah QcP Qa6 Qb5 Qbl QfS QbT Qaq Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Import QaO6 QbSs QfG Qb2 Qb7.

Theorem YivG input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->
Yj s msg 24=Word target ->YbO sys bo arr pl rows n bs cell ->
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
exists post last YHB,
reached YaF s YvJ post /\
evaluate(YvJ,post)=(Ydq raised rv,last) /\Yl t=Yl last /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(Yaj post msg 152 first /\Yc8 post child msg) /\
YaR post bs tx msg fence first owns /\
forall a,YgB pl bo a ->memory post a=memory s a.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & recipient & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
rewrite TargetWord in Word;injection Word as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq raised rv,end_))in R.
destruct(YEp raised YaF s call end_ _ _ _ _ _ _ _ target rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(base & len & Region & W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:YfN ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yzl s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YbzX input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(Yzl ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Handles:Yaj post msg 152 first /\Yc8 post child msg).
{ assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(YbN _ _ _ _ Next).
+ unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
-
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros a FieldA.
pose proof(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(YPX ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Before)as Scans.
pose proof(YfV1 input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys(Yn _ _ _ _ _ _ Dispatch Visit)TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia)U P Call Cut a FieldA)as Saved.
change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite Saved.
change(memory(Yl ent)a=memory s a);now rewrite En,Same.
Qed.
End QcEM.

Module QcEN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QaO6 Qem QbX Qas QrB Qsw QaI QZ Qkj Qap Qbq QbM QKy Q9N QU9 QaoK Qayj Qawj QbC Qjn Qarl QsF Qbc Qac Qaa QJ Qaf QQ QG QN QT Qb2D QcP QbT QaA QY Qad Qae QNI Qbl QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QaJ9 Qap QaE QQ QG Qai QaW Qbn Qbo Qad Qae.
Import Parameters.
Import Qbt Qft Qbeg Qb1 QfU QYN.
Theorem YegM {F}(start en s t:state 64 F)lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(protect:word 64->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaF en ->
reached YaF en YvJ s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YD en child ->YdJ child ->YG child ->Yj en child 112=Word msg ->Ya s(strlit "msg")msg ->
Yaj s msg 152 first ->Yc8 s child msg ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR s bs tx msg fence first owns ->
evaluate(YvJ,s)=(Ydq raised rv,t) ->lower<=clock t ->
(forall copied last key stop,reached YaF en Yj8 copied ->
evaluate(Yj8,copied)=(None,last) ->
Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
YaR copied bs tx msg fence first(Yag owns key stop) ->
YaV copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yaj copied msg 152 first ->Yc8 copied child msg ->
forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory copied a) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros M0 Base Root Site U P Ev Cells Fr Link Msg First Handle G C Warm Run Time Rest a Protected Low.
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Site))as M.
change(evaluate(YauX,s)=(Ydq raised rv,t))in Run.
assert(Guard:exists gate ended,reached YauX s Ye3 gate /\
Ya gate(strlit "msg")msg /\Yl gate=Yl s /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply YaVh|eapply YJx];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaV(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(Yzl s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yaj gate msg 152 first).
{ change(Yaj(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Yc8 gate child msg).
{ change(Yc8(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaR gate bs tx msg fence first owns)
by(change(YaR(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(Older:memory gate a=memory s a)by(change(memory(Yl gate)a=memory s a);now rewrite Frame).
pose proof WarmGate as(h0 & os & fs & ws & H0 & A0 & Max & BsEnd & TxEnd & Gap0 & MsgEnd & FEnd & _).
assert(EndTime:lower<=clock ended).
{ pose proof(YaN _ _ _ _ Here)as T;rewrite Run,Eval in T;cbn[snd]in T;lia. }
assert(Final:forall arm,reached Ye3 gate Yfn arm ->
evaluate(Yfn,arm)=(Some(panSem.Return rv),ended) ->memory ended a=memory arm a).
{ intros arm FinalAt FinalRun.
change(w2n h0<=scratchStart)in Max.
refine(YRT start en arm ended lower child msg rv a M0 Base U P Root Ev Cells Fr Link
(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Here FinalAt))ltac:(lia)_ _ FinalRun EndTime);
intros Eq;subst a;rewrite Yq in Low by(pose proof(w2n_lt h0);lia);lia. }
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory ended a=memory s a).
destruct(YG6 gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ subst raised;destruct Skip as(Next & Finish);rewrite(Final gate Next Finish);exact Older. }
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(YbN _ _ _ _ At)as Domain.
pose proof(QNI.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Y9E gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc & Cc).
assert(FirstCopied:Yaj copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(head0 & os1 & fs1 & ws1 & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKy gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(CopyFrame:memory copied a=memory gate a).
{ unfold Yo in H0,Ptr;rewrite H0 in Ptr;injection Ptr as <-;apply Keep;left;lia. }
assert(Write:memory last a=memory gate a).
{ destruct raised.
- change(evaluate(Yj8,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(YbM0 copied last rv(proj1(path_mapped _ _ _ _ Mg At))Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory;now rewrite Memory.
- rewrite(Rest copied last hp stop(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Here At))
Tail Key Al Room New Gc Cc FirstCopied WarmHandle a Protected Low);exact CopyFrame. }
assert(Arm:memory arm a=memory gate a)by(change(memory(Yl arm)a=memory gate a);now rewrite End).
unfold YaAF in Back;destruct raised;[subst arm|destruct Back as(Next & Finish);rewrite(Final arm Next Finish)];now rewrite Arm.
Qed.
End QcEN.

Module QcEO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QDw.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.

Local Abbreviation CBefore := (Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YjZB ceiling(s t:state 64 F)addr:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->CBefore ceiling t /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YdJ6 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yv item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.

Theorem YjZw ceiling(s t:state 64 F)addr ret:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YdJ6 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaC(Yv item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End QcEO.

Module QbXf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QDw QaA Qas QdV Qaz QBj Qcp Qip QaB QaW Qac Qa0 QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QaFf QcEO Qaq.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore := (Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YeOo ceiling(s t:state 64 F)addr rv base len a:
owns base len ->YA base len a ->
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->
CBefore ceiling last /\memory last a=memory en a) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t /\memory t a=memory s a.
Proof.
intros Owned Cell M Cat Q Addr Witness Run.
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u /\memory u a=memory s a)
_ _ _ s t addr rv M(conj Cat eq_refl)Q Addr _ Run).
- intros u v Frame[Cu Word];split;[exact(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
change(memory(Yl v)a=memory s a);now rewrite Frame.
- intros u v key Mu[Cu Word]Query Key Mark.
destruct(YjZB bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv & Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v key r Mu[Cu Word]Query Key Mark.
destruct(YjZw bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv & Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v r Here[Cu Word]End Time;destruct(Witness u v r Here Cu End Time)as(Cv & Keep);exact(conj Cv(eq_trans Keep Word)).
Qed.
End OwnedAccountLookup.
End QbXf.

Module QbGe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDw QaFf QbJs QaA Qage QM5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qcp QsQ QbR Qaj Qan Qcs Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qb2 QbXf Qa1Q QfN QfW QaN Qad Qbn Qaq Qb5 Qa0.
Theorem Ylt1 input ctxt s0 k b out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->
owns base len ->YA base len a ->w2n pl<=w2n a ->
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
refine(YeOo bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm & Catalog)End Ct.
pose proof(YnF en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(YaH _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
destruct(YaEF input ctxt s0 k b sys _ en pl target lower D Beacon Pl Sys Target Tsys U P AtW)as(nib0 & N0 & Nlow & Sponge & PlLow).
pose proof Warm as(h0 & os & fs & ws & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Owned)as(_ & _ & Top).
apply(YjH en last a v(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Visit));[|exact End].
exact(initialized_witness_word input ctxt s0 k en last h0 nib0 a lower v D Visit Hp Hi ltac:(destruct Word;lia)N0 ltac:(lia)ltac:(lia)U P End Ct'). }
split.
- exact(YaCL input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yc6u input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End QbGe.

Module QbGf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbNL QDw QrB QoD Qe4 QBX Qau Qem QaA QzA Qbo Qage Qas QbX Qaz QbR Qaj Qan QbN Qac Qgh Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Import QbGe Qae Qad Qb2 Qbn Qaq Qb5.
Theorem YltU input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->
owns base len ->YA base len a ->w2n pl<=w2n a ->
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\memory z a=memory s a).
{ apply(Ylt1 input ctxt s0 k b0 out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a
Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\memory mid a=memory b a ->Catalog t /\memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(Yl t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YnF b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ pose proof Warm as(h0 & os & fs & ws & Hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as <-.
destruct(Bounds base len Owned)as(_ & _ & Limit);apply Keep;destruct Word;lia. }
split.
- exact(YGD b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Y9E b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.



Theorem YltT input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->
owns base len ->Ybp bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YA base len a ->w2n pl<=w2n a ->
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned _ Word Low.
exact(YltU input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low).
Qed.
End QbGf.

Module QbSt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbGb QDw QbCL Qsw QPB Qem QaA Qa6 QVo QfU Qage Qas Qaz QbR Qaj Qan Qe4 Qgh Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).

Import QbGf QC0 Qm8 QqA Qby Qb2 Qbn Qaq Qb5.
Theorem YltZ input ctxt s0 k b0 out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->
owns base len ->Ybp bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YA base len a0 ->w2n pl<=w2n a0 ->
(w2n a0+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a0) ->
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Beacon Pl Target Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\memory mid a0=memory s a0).
{ apply(YltT input ctxt s0 k b0 out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0
Cover CellFit BufFit ltac:(lia)D Beacon Pl Target Owned Region Word Low Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(YoV input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(Ydgv code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk ltac:(lia)ltac:(lia)CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Result.
change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End QbSt.

Module QcEP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA3 QbSq QbNM Qsw QrB QaA QcP Qage Qas Qap QaI QU9 QsF Qem Qad QbT Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Import Parameters.
Import Qb2D Qbc4 QaX QaTG QZ.
Theorem YetO {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns(observe:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 first ->Yaj copied msg 152 first ->
YaR copied bs tx msg fence first owns ->
YfN copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
(forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart) ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
YfN warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
forall b len a,observe b len ->YA b len a ->memory warmed a=memory copied a.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Ranges Run.
set(W:=fun s:state 64 F=>forall b len a,observe b len ->YA b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(Yaah fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(YnF copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(YbGV copied last child first key bs tx msg fence first owns
(fun s=>YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)
(fun s=>YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte;split;[|intros b len a Seen Cell;now rewrite Mem].
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
exact(proj2(Y9E copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge[Before Saved];split;[|intros b len a Seen Cell;rewrite(FeeKeep s t fee Ms Es Charge a ltac:(pose proof(Ranges b len Seen);destruct Cell;lia));apply Saved with b len;assumption].
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(Ye1N s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write[Before Saved];split.
2:{ intros b len a Seen Cell;specialize(Ranges b len Seen)as(L & Size & Below & Limit).
pose proof Tables as(hp & old1 & fresh1 & warm1 & Ptr & _).
rewrite(Ydet s t child first key bs tx msg fence first owns hp b len Ms Name Es Ss Field Tables Ptr L Size Below Write a Cell);exact(Saved b len a Seen Cell). }
exact(proj2(Yfh3 s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End QcEP.

Module QcEQ.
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
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr QaA3 Qawj.
Import QaoK QVo QPB.
Import QAY.
Import Qas Qbq QsF Qb1 QbSt QcEP Qsw QDw QaE QfU Qkj QaJ9 Qb2 Qbn Qap QawZ QY.
Theorem YioJ input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:
let owns:=Yag parent key stop in
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch Yj8 copied ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YD dispatch child ->YdJ child ->YG child ->Yj dispatch child 112=Word msg ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->
Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
Yaj copied msg 152 first ->Yc8 copied child msg ->
YaR copied bs tx msg fence first owns ->YfN copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->YA base len a ->
w2n pl<=w2n a ->(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->
88<=w2n a ->w2n a+8<=w2n msg ->
evaluate(Yj8,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab & Ec & Wc & Fd);rewrite(proj2 First)in Fd;injection Fd as <-.
assert(Slot:Yaj copied child 168 first)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof Group as(h & old & fresh & warm & Hp & _ & Max & BsEnd & TxEnd & GapF & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall(b:word 64)len,b=n2w 88 /\len=w2n msg-88 ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart).
{ intros b len0[-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n YF)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(YrT key stop parent Al Gap)]).
destruct(YetO copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _
(fun b len Own=>or_introl(Cover b len Own))Mc Fr K Ec Slot First Group Catalog(proj1 Query)(proj2 Query)Obs Run)
as(warmed & fin & Warm & TailRun & Back & Kw & Gw & Cw & WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(Yn _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last0 & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(YM0:=ex)in * end.
assert(Tm:lower<=clock ef).
{ pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)YM0)
by(exact(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed YM0 eq_refl(conj Gw Cw))).
pose proof(YltZ input ctxt s0 k b0 out sys dispatch YM0 ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)target base len a
(fun b len Own=>or_introl(Cover b len Own))Cell Buf Early Arr Order D Beacon Pl Target(or_introl(Cover base len(or_introl(or_introl Region))))Region Word Above Apart Out Sys Scope
(Yn _ _ _ _ _ _ At Entry)Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in * end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a(memory post_state a)Me Ev Cells Link _ _ post_state _ last0(Yn _ _ _ _ _ _ At Resume)eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(Yl last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep(n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcEQ.

Module Qchu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qm8 QAp Qem QbX Qas QCy Q57 QfU Qjn QMt Qm7 Qir Qap QaI Qbq QbR Qan Qaz QY Qac QaB Qai QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QPB Qa8f QDw Qage Qsw QZ QkV Qkj QiN Qy7 Qce Qah QcP Qa6 Qb5 Qbl QfS QbT Qaq Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Import QaO6 QbSs QfG Qb2 Qb7.

Import QcEM QcEN QcEQ QbNO Qm8 QqA QaE Qb1 Qau.
Theorem Yiwd input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->
Yj s msg 24=Word target ->YbO sys bo arr pl rows n bs cell ->
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
forall a,YgB pl bo a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time a Field Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Ms);apply(Yca s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YivG input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)
as(post & last & val & Next & Tail & End & Msg & Code & Gr & Cat & (Slot & Wh) & Ready & Prefix).
pose proof(YaN _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(Yl t)a=memory s a);rewrite End;change(memory last a=memory s a).
rewrite <-(Prefix a Field).
refine(YegM start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
(YgB pl bo)M(Yad _ _ _ D)Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia)_ a Field Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L.
pose proof Prior as((Bs & PlLow & PlEnd & _) & (index & previous_heap & key0 & j & owner & tab & _ & Key0 & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ & _).
destruct(YoV input ctxt s0 k out _ sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key0;injection Key0 as <-.
pose proof(YuZ input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(Yds6 pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)x F)as(Above & Apart).
destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)F)as(base & len & R & W).
exact(YioJ input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len x
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W Above Apart ltac:(lia)L Copy).
Qed.
End Qchu.

Module QcXb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY3 Qci QhL QdH QhJ QAf Qcl QaM QZ QaB Qbo Qad Qae Qbl Qft QaQ Qau QN QT Qaf QJ QQ QG Qag Qac Qbg QVs Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yg8Q input ctxt s0 k lower s u hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(Ylj "frame_start")Ycq u prepared s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
globals u=globals s /\table_heap_frame s u hp hp.
Proof.
intros D start U P Site Time Path Ptr Align High.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yauc start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yaxq input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(YOm en s(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfW _ _ _ _ _ Path)as(last & E & Data).
destruct(YSD s last rec(YN _ _ C _ _ Site)Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
pose proof(YZY _ _ _ _ _ Path _ _(reached_root prepared s))as Visits.
split;[exact Gl|constructor].
- exact Ptr.
- unfold Yo;now rewrite Gl.
- exact Align.
- exact(conj(N.le_refl _)High).
- now rewrite Gl.
- now rewrite Gl.
- exact(YbN _ _ _ _ Visits).
- exact(Qbg.reached_byte_order _ _ _ _ Visits).
- intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yy)with scratchStart in High;lia.
Qed.
End QcXb.

Module QbNP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcXb Qcl QaM QaB QbhQ QcP QbM Qsw QaA QbX Qas Qage Qbo Qad Qft QaQ Qaj Qab QN QT Qaf QJ QQ QG Qac Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Ylfy input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(Ylj "frame_start")Ycq u prepared s ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
globals u=globals s /\
YaR u bs tx msg fence first owns /\
YfN u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(Yg8Q input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl & Frame).
split;[exact Gl|].
exact(YeOd s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(Yae false))Gl)).
Qed.
End QbNP.

Module QbXg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q2l QbNP QEJ QjD QeG QaA QcP Q4B QDw Qsw Qas Qap QbK QaE Qcl Qai Qag Qac QaQ QaK Qaa Qaj Qab QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yknq input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->YD s child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Ycq,s)=(Some(panSem.Return(ValWord child)),t) ->
exists head last out,
reached Ycq s driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last /\
(YjC s child ->
YaR head bs tx msg fence first owns /\
YfN head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P Site Time Ev Cover Group Catalog Run.
pose proof(YzY s bs tx msg fence first owns _ Cover Group)as Narrow.
destruct(YbtJ input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site Time Ev Narrow Run)as(en & mid & rv & head & last & out & Entry & In & Init & Head & Framed & Drive & End & Tables).
exists head,last,out;split;[exact Head|split;[exact Drive|split;[exact End|]]].
intro Quiet.
destruct(YUF input ctxt s0 k lower s child D U P Site Time Ev)
as(rec & Fr & Cur & Floor & Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Entry))as Me.
pose proof(YeD input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")
D(Yn _ _ _ _ _ _ Site Entry)ltac:(cbn;auto))as Empty.
assert(Ev':YD en child)by(change(YD(Yl en)child);now rewrite In).
assert(Cur':FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yl en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(Quiet':YjC en child)by(change(YjC(Yl en)child);now rewrite In).
assert(Group':YaR en bs tx msg fence first owns).
{ change(YaR(Yl en)bs tx msg fence first owns);now rewrite In. }
pose proof(Yzl s en bs pl rows n bo arr tx log buf cell directory floor _ In Catalog)as Before.
pose proof(Ykok en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover
Me Empty Ev' Cur' Fr Floor Gap Quiet' Group' Before Init)as After.
exact(@YDc _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(w2n fence)mid head Framed After).
Qed.
End QbXg.

Module Qbm9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY3 Qci QhL QdH QhJ QAf Qcl QaM QZ QaB Qbo Qad Qae Qbl Qft QaQ Qau QN QT Qaf QJ QQ QG Qag Qac Qbg QVs Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YayC input ctxt s0 k lower s u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(Ylj "frame_start")Ycq u prepared s ->
globals u=globals s /\forall a,w2n a<scratchStart ->memory u a=memory s a.
Proof.
intros D start U P Site Time Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yauc start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yaxq input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(YOm en s(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfW _ _ _ _ _ Path)as(last & E & Data).
destruct(YSD s last rec(YN _ _ C _ _ Site)Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
split;[exact Gl|];intros a Low;rewrite <-Mt;apply Keep;intro Eq;subst a;rewrite Yq in Low by lia;lia.
Qed.
End Qbm9.

Module Qbna.
Import QCy.
Import QaA.
Import QdE QaQ QbJ.
Import QA0 Qb4.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.

Import QW8 QMt Qjn QKy Q9N.
Import Qkj.

Import QY3 QjN.
Import QbF QhH QjD QeG Qbs Qcl QaQ QAA QgB QbK Qa6 QaE.
Import Qap QZ QkV Qel.
Theorem Yb2i input ctxt s0 k lower s t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->YD s child ->

evaluate(Ycq,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached Ycq s(Yh guestFn_frame_start)en /\Yl en=Yl s /\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Ycq s driver head /\Yl head=Yl mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last /\
(YjC s child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P Site Time Ev Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YUF input ctxt s0 k lower s child D U P Site Time Ev)as(rec & Fr & Cur & Floor & Gap).
destruct(YaB start_call YDi s t _ eq_refl Run)as(next & Call & Tail).
destruct(YcW s next None _ _ Call)as(p & ls & sh & rv & mid & Ent & Body & End & _).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reached Ycq s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycq s YDi next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaB drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(YcW next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached Ycq s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yl t=Yl back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet a Low;change(memory(Yl head)a=memory s a);change(Yl head)with(Yl next);rewrite End.
assert(Empty:Ybd en)by(exact(YeD input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(Yn _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
apply(proj2(Yag8 en mid child rec rv Ms Empty Ev Cur Fr Gap Quiet Body));split.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I.
destruct(YsU child Fr)as(High & Base);change scratchEnd with 2965299200 in High.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qbna.

Module Qb9j.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXg QbNP QeG Qsw QaA QcP Qas Qap QaE Qai Qcl QaM QjN Qaa Qac Qag QaW QaQ QaB QaK QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm9 Qbna.
Theorem YgFN input ctxt s0 k lower s t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock t ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch head last out,caller_path(Ylj "frame_start")Ycq launch prepared s /\
reached prepared s Ycq launch /\reached Ycq launch driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last /\
(YjC launch child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev Run.
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(Yjy _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaN _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YayC input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names & Keep).
assert(Active:YD launch child)by(unfold YD;now rewrite Names).
destruct(Yb2i input ctxt s0 k lower launch launched child D U P(Yn _ _ _ _ _ _ At Visit)ltac:(lia)Active Actual)
as(en & mid & rv & head & last & out & Entry & In & Init & Head & From & Drive & End & Saved).
exists launch,head,last,out;split;[exact Path|split;[exact Visit|split;[exact Head|split;[exact Drive|split;[exact(eq_trans Frame End)|]]]]].
intros Q a Bound;exact(eq_trans(Saved Q a Bound)(Keep a Bound)).
Qed.
End Qb9j.

Module QbNQ.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QZo QLG.
Import Qb1 QAf Qai QdC.
Import QhH QeG QbhK QhL Qci Qcl QaM QaB Qap QZ Qbq Qbh QgS Qlg.
Import Q9k.
Import Parameters.
Lemma Ye9m {F}(post launch:state 64 F)child rec msg target:
code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->
caller_path(Ylj "frame_start")Ycq launch prepared post ->
Yj post child 112=panSem.Word msg ->Yj post msg 136=panSem.Word(n2w 0) ->
(Yj post msg 168=panSem.Word(n2w 1) \/(Yj post msg 104=panSem.Word target /\ (memory launch target=memory post target ->YPk launch target))) ->YjC launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices.
destruct(YfW _ _ _ _ _ Path)as(z & Prefix & Data);destruct(YSD _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->Yj launch msg i=Yj post msg i).
{ intros i I;unfold Yj;apply Heap;rewrite Yq by lia;lia. }
assert(L:Yj launch child 112=panSem.Word msg).
{ unfold Yj;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia]. }
destruct Choices as[Dis|(Code & Test)].
- destruct(Yj launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End QbNQ.

Module QbCN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm8.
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
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Theorem YgFz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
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
Publish tx log buf directory msg fence first floor packet stop mid returned) ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
Yj after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists mid returned,Yl mid=Yl tailfin /\Yl before=Yl returned /\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
(YAL false after after tailfin(ValWord child) /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
YfN launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ YHB,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached Yax after YaF dispatch /\
YfN dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj dispatch msg 152 first /\
reached YaF dispatch YvJ post /\
evaluate(YvJ,post)=(Ydq raised val,end_) /\
Yl ended=Yl end_ /\Yl finish=Yl ended /\
YAL raised after finish tailfin(ValWord child) /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaj post msg 152 first /\
Yc8 post child msg /\
YaR post bs tx msg fence first owns /\
YbqB post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
YaR finish bs tx msg fence first owns /\
YfN finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
YfN launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
YaR tailfin bs tx msg fence first owns /\
YfN tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YaQt input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target /\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr & Low & High & To & _);rewrite TargetAtChild in To;injection To as <-;auto. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop;split;[exact JournalName|].
split;[exact(Yn _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(YcDf after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised & dispatch & ended & val & finish & (Dispatch & Eval & End & Journal & Ev & Field & Recipients & W & Group & Gr & Catalog & FirstDispatch & FinishChild & JournalStable & (depth & Prep & Depth & DepthData & DepthDispatch & DispatchFrame)) & RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(YdNb after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)
as(launch & AtLaunch & LaunchRun & ActiveChild & Tables & Bound & Memory).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & Flag & _).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]].
split.
- unfold dispatch_startup_fields,Yj in *;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaN _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaN _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Yf0 dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaN _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yue start after depth dispatch lower child _ M
(Yad _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))
ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(YsU child(proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
destruct(Yltc input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)
as(post & end_ & YHB & Post & Continue & Return & Message & Code & New & NewCatalog & FirstPost & HandlePost & WarmPost).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Dispatch Post))as MapPost.
pose proof(YfQw post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->
YaR finish bs tx msg fence first owns /\
YfN finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
YfN launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(YjPg input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables & Final).
assert(TablesFinish:YaR finish bs tx msg fence first owns).
{ change(YaR(Yl finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(Yzl ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yl finish));rewrite End;exact(YP _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain & _ & Byte & _).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yl finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbN _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yl finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QNI.reached_byte_order _ _ _ _ Dispatch). }
destruct(YdNb after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)
as(launch & AtLaunch & LaunchRun & ActiveChild & LaunchTables & LaunchCatalog & Memory).
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YzY dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yaj dispatch child 112 msg).
{ split;[exact(Yca dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd0W input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)
as(ChildPtr & Transfer & CodeField).
assert(SameOperand:Yj dispatch msg 104=Yj after msg 24).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & _).
unfold Yj in *.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr & _ & _ & _ & _ & _ & Flag & _).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite <-SameOperand]]. }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]].
split.
- unfold dispatch_startup_fields,Yj in *;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yj dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(Yd0V input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first target D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yj in *;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->
YaR tailfin bs tx msg fence first owns /\
YfN tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intro Exn;subst raised.
destruct(YfVf post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as(Tables & Bound).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler & done_ & H & HandlerFrame & Handler & EndTail & Names & Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaR handler bs tx msg fence first owns).
{ change(YaR(Yl handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(Yzl end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YD handler child)
by(change(YD(Yl handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaN _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(YgnM start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first
(ValWord child)owns Cover M(Yad _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)
as(AfterHandler & AfterCatalog).
split.
- change(YaR(Yl tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- exact(Yzl done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog). }
exists raised,dispatch,ended,val,finish,post,end_,YHB;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj Copy(conj Finished Exceptional)).
Qed.
End QbCN.

Module QbXh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import Qbm8.
Import QbCN.
Theorem YgXf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
Yj after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->
Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(YAL false after after tailfin(ValWord child) /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
YfN launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ YHB,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached Yax after YaF dispatch /\
YfN dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj dispatch msg 152 first /\
reached YaF dispatch YvJ post /\
evaluate(YvJ,post)=(Ydq raised val,end_) /\
Yl ended=Yl end_ /\Yl finish=Yl ended /\
YAL raised after finish tailfin(ValWord child) /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaj post msg 152 first /\
Yc8 post child msg /\
YaR post bs tx msg fence first owns /\
YbqB post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
YaR finish bs tx msg fence first owns /\
YfN finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
YfN launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
YaR tailfin bs tx msg fence first owns /\
YfN tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(YaR mid bs tx msg fence first owns ->
YfN mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR returned bs tx msg fence first owns /\
YfN returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
destruct(YgFz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(YczA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result) & Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop.
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj _ Cases))))))))))))))).
intro Layout.
destruct(YDc bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables & Catalog).
exact(YDc bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
Qed.
End QbXh.

Module Qa5n.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import QU5 QbB QhG Qax Qch QaU QG QaQ QN QT QJ Qaf.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Example system_prepared_parent_ok:excludes_site(YhI Yabf(Yi6 Yabf))(fun _=>true)body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yahc {F}(sys entry ready:state 64 F):
code sys=Yi ->reached body sys preparation entry ->reached body sys prepared ready ->
evaluate(preparation,entry)=(None,ready).
Proof.
intros C At Next.
destruct(proj1 preparation_origins)as((D & T) & Only & _).
destruct(Ygb Yabf _ _ D T body sys ready prepared C system_prepared_parent_ok eq_refl Next eq_refl)
as(p & u & Parent & Child & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C Parent Matched)as In.
assert(G:YeS(Yi6 Yabf)body=[after_open_site]).
{ change(YeS(Yi6 Yabf)QG.entry_call=[after_open_site]);exact Only. }
rewrite G in In;destruct In as[<-|[]].
assert(H:reached body sys preparation u)by(eapply reached_child;[exact Parent|apply seq_left_run]).
assert(entry=u)by(exact(YLP sys entry u C At H));subst entry.
unfold after_open_site in Child;inversion Child;subst;assumption.
Qed.
End Qa5n.

Module QcXc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXg QbNP QeG Qsw QaA QcP Qas Qap QaE Qai Qcl QaM QjN Qaa Qac Qag QaW QaQ QaB QaK QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm9 Qbna.
Import Qb9j QbNQ QjD Q7E QbJ QaN Qb2 QU QkV Qap QaE QY Qau.
Theorem YiMj input ctxt s0 k b sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys ->
Yl sys=Yl b ->Ya sys(strlit "target")target ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->YD s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
Yj s child 112=Word msg ->Yj s msg 136=Word(n2w 0) ->
(Yj s msg 168=Word(n2w 1) \/Yj s msg 104=Word target) ->
(Yj s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head /\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\(exists u,caller_path(Ylj "frame_start")Ycq u prepared s /\YjC u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Beacon Enter Frame Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(Yn _ _ _ _ _ _ Beacon Enter)as Sys.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YgFN input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)
as(launch & head & last & rv & Path & Visit & At & Drive & End & Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(YayC input ctxt s0 k lower s launch D Un Pn Root ltac:(lia)Path)as(Names & _).
assert(A:YD launch child)by(unfold YD;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(YaN _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(Ycq,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(YUF input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia)A)as(rec & Fr & Cur & Floor & Gap).
rewrite Names in Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:YjC launch child).
{ refine(Ye9m s launch child rec msg target(YN _ _ C _ _ Root)Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(Ydvz input ctxt s0 k sys lower target b D Beacon Enter Frame Target
ltac:(pose proof(YaH _ _ _ _ Scope);lia)U P Ycq launch Lroot(eq_trans Held Saved)). }
destruct(YsU child Fr)as(H & _);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(Yn _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End QcXc.

Module QbXi.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXg QbNP QeG Qsw QaA QcP Qas Qap QaE Qai Qcl QaM QjN Qaa Qac Qag QaW QaQ QaB QaK QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yc2o input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock t ->YD s child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch launched head last out,
reached prepared s Ycq launch /\
caller_path(Ylj "frame_start")Ycq launch prepared s /\
globals launch=globals s /\lower<=clock launch /\
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) /\
Yl t=Yl last /\
reached Ycq launch driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\
YD launch child /\YaR launch bs tx msg fence first owns /\
(YjC launch child ->
YaR head bs tx msg fence first owns /\
YfN head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P At Time Ev Cover Group Catalog Run.
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(Yjy _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaN _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(Ylfy input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P At ltac:(lia)Path Cover Group Catalog)as(Names & Tables & Before).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YD launch child)by(unfold YD;now rewrite Names).
destruct(Yknq input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P(Yn _ _ _ _ _ _ At Visit)ltac:(lia)Active Cover Tables Before Actual)
as(head & last & out & Head & Drive & End & Preserve).
exists launch,launched,head,last,out;split;[exact Visit|split;[exact Path|split;[exact Names|split;[exact LaunchTime|]]]].
exact(conj Actual(conj(eq_trans Frame End)(conj Head(conj Drive(conj Active(conj Tables Preserve)))))).
Qed.
End QbXi.

Module QaFA.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import QaM QJ.
Local Opaque evaluate.

Lemma YY8 {F} mark target(x y:state 64 F)p s:
caller_path mark target x p s ->caller_path mark target y p s ->x=y.
Proof.
intros Path;revert y.
induction Path as[Hit|k sh e q s v Miss Arg Shape Next IH|a b s mid Miss Prefix Next IH|
k sh f args q s pc ls rt v mid Miss Entry Body Binding ReturnShape Next IH];
intros y Other;inversion Other;subst;try congruence.
- match goal with K:caller_path mark target y q(set_var k ?w s) |- _ =>
assert(w=v)by congruence;subst;exact(IH y K)
end.
- match goal with K:caller_path mark target y b ?end_ |- _ =>
assert(end_=mid)by congruence;subst;exact(IH y K)
end.
- destruct Entry as(vs & Args & Lookup & Clock).
match goal with E:entry_call s f args ?pc' ?ls' ?rt' |- _ =>
destruct E as(vs' & Args' & Lookup' & Clock');
assert(vs'=vs)by congruence;subst vs';
assert(pc'=pc)by congruence;assert(ls'=ls)by congruence;subst
end.
match goal with K:caller_path mark target y q(set_var k ?w(set_locals(locals s) ?end_)) |- _ =>
assert(w=v)by congruence;assert(end_=mid)by congruence;subst;exact(IH y K)
end.
Qed.
End QaFA.

Module QbJt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXg QbNP QeG Qsw QaA QcP Qas Qap QaE Qai Qcl QaM QjN Qaa Qac Qag QaW QaQ QaB QaK QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm9 Qbna.
Import Qb9j QbNQ QjD Q7E QbJ QaN Qb2 QU QkV Qap QaE QY Qau.
Import QbXh Qa5n QcXc QU5 Qb7 QbR Qbt Qft QagH Qadv QFx QbfV QaA Qad QbXi QaFA QZd Qsw.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhwV input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b body sys ->Yl sys=Yl b ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->YD ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
Yl t=Yl last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=QbC.Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
YaR head bs tx msg fence first owns /\YfN head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(Ylj "frame_start")Ycq u prepared ready /\YjC u child.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YgXf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Beacon Enter))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(Yahc sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YD launch opened /\
YaR launch bs tx msg fence first(QbC.Yag
(YR bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YfN launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & YHB & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(Yaif sys ready launch C Scope(Yn _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as <- <-.
pose proof G as(h & os & fs & ws & _ & _ & Max & BsEnd & TxEnd & Gap & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yj ready msg 168=Word(n2w 1) \/Yj ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yj ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(YiMj input ctxt s0 k b sys ready t child lower msg target D Beacon Enter Frame Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))
as(head & z & ret & Head & Drive & Back & (launch & Path & Quiet) & Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Beacon(Yn _ _ _ _ _ _ Enter Scope))as Global.
set(owns:=QbC.Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(Yc2o input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u & uend & actual & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(launch=u)by(exact(YY8 _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YVj sys actual head C(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ Visit Site))(Yn _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End QbJt.

Module Qb9k.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXg QbNP QeG Qsw QaA QcP Qas Qap QaE Qai Qcl QaM QjN Qaa Qac Qag QaW QaQ QaB QaK QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm9 Qbna.
Import Qb9j QbNQ QjD Q7E QbJ QaN Qb2 QU QkV Qap QaE QY Qau.
Import QbXh Qa5n QcXc QU5 Qb7 QbR Qbt Qft QagH Qadv QFx QbfV QaA Qad QbXi QaFA QZd Qsw.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbJt.
Theorem Yfno input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b body sys ->Yl sys=Yl b ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->YD ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
Yl t=Yl last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=QbC.Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
YaR head bs tx msg fence first owns /\YfN head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\forall a,w2n a<scratchStart ->memory head a=memory ready a.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YhwV input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut)
as(head & last & ret & Head & Drive & End & Catalog & Words & Launch).
exists head,last,ret;exact(conj Head(conj Drive(conj End(conj Catalog Words)))).
Qed.
End Qb9k.

Module QcrZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbtU QmN Qan Qa6 QaW.
Import QbCM Qap QaMQ QaE QAE QdH Qae.
Import Qcht QaN Qchu QfG Qb2 Qm8 QqA Qa1Q.
Theorem Yh0X input ctxt s0 k b out sys lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
lower<=clock(snd(evaluate(body,sys))) ->YbO sys bo arr pl rows n bs cell ->
w2n cell+8<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall s t child,reached body sys prepared s ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,YgB pl bo a ->memory t a=memory s a) ->
YcC9 sys lower bs pl rows n bo arr cell(YgB pl bo).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell U P Prepared.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
refine(YfcD input ctxt s0 k sys lower bs pl rows n bo arr cell _
D Root U P Prepared _).
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(YoV input ctxt s0 k out body sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(YaH _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YaEF input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)
as(nib & Nib & Nlow & Sponge & PlLow).
exact(Yiwd input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out(Yn _ _ _ _ _ _ Sys Path)Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia)ltac:(lia)Cell BufFit KeyEnd ltac:(lia)
Cover Warm Catalog Leaf U P Run Cut).
Qed.
End QcrZ.

Module QzJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbtU QmN Qan Qa6 QaW.
Import QbCM Qap QaMQ QaE QAE QdH Qae.
Import Qcht QaN Qchu QfG Qb2 Qm8 QqA Qa1Q.
Import Qb9k QcrZ Qage QaK Qa1.
Import Qv9 QaR.
Definition Yc7z {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):=
YZ s bs tx msg fence first owns /\YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n fence).


Import QjG Qk2 Qar QaG.
Lemma YWJ {F}(s t:state 64 F)hp owns rows:
Yl t=Yl s ->YcS s hp owns rows ->YcS t hp owns rows.
Proof.
intros Frame[All Peers];split;[|exact Peers].
intros r I;destruct(All r I)as((Base & Width & Wide & Content) & Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Wide|]]]|exact Apart].
apply(Ylh s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl
(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a)Frame).
Qed.
Lemma Ye3P {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
Yl t=Yl s ->
Yc7z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yc7z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros Frame[Tables(hp & segments & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads)].
split.
- destruct Tables as(h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWJ s t h owns _ Frame Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWJ s t hp _ _ Frame Group).
all:try exact(Yty s t hp dir segments records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End QzJ.

Module QME.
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
Lemma YuV {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(YaP s base)specs xs ->List.Forall2(YaP s base)specs ys ->
(forall r,List.In r xs ->Ybb s hp r) ->(forall r,List.In r ys ->Ybb s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaP s base spec ?peer|-_=>
assert(E:r=peer)by(apply(Ya6 s hp top r peer
(Rx r(or_introl eq_refl))
(Ry peer(or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Theorem YkXE {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first:
Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YEc s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YazS s pl rows n bs ->(exists idx,YEB s bo arr idx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
w2n arr+128<=floor ->w2n(YE bs)+64<=w2n arr+128 ->
YbO s bo arr pl rows n bs cell.
Proof.
intros(hp & os & fs & ws & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds)
(top & parts & records & zones & old & fresh & r & H' & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Payload Journal Log Buf Al Lo End Before KeyEnd.
unfold Yo in H,H';rewrite H in H';injection H' as <-.
assert(Ident:os=old).
{ apply(YuV s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(Rold:forall q,List.In q old ->Yay s hp q).
{ intros q I;exact(Strong q(in_or_app _ _ _(or_introl I))(or_introl I)). }
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+ split.
* intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(_ & Away).
split;[exact(Rold x I)|intros b k p m R S;exact(Away b k p m(or_introl R)S)].
* intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+ split;[rewrite !map_app in Unique;exact(NoDup_app_remove_r _ _(NoDup_app_remove_r _ _ Unique))|split;[intros b k R;exact(Bounds b k(or_introl(or_introl R)))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer & In & Segment)]]Piece.
* exact(Apart b len p bytes(or_introl Prefix)Piece).
* pose proof(proj2(Yc1 s hp r p bytes Ready Piece));right;lia.
* apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+ split.
* intros items Bind All;assert(items=old)by(exact(Yt9 s hp hp bs _ items old Bind B All Rold)).
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
* intros q K Q;rewrite Name in K;injection K as Eq.
assert(r=q)by(exact(Ya6 s hp hp r q(YaO s hp r Ready)(YaO s hp q Q)Eq));now subst.
+ destruct Regions as(BlockRegion & _ & Cell & K & S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj BlockRegion(conj Cell(conj K S))))))).
Qed.
End QME.

Module QYP.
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
Import QaA.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import Qby QME Qrk Qv9 QaG.
Lemma YawH {F}(s:state 64 F)bs rows members spec:
List.Forall2(YaP s bs)rows members ->List.In spec rows ->
exists r,List.In r members /\YaP s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item & I & R);exists item;split;[now right|exact R].
Qed.
Theorem YkXu {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp cell dir floor ceiling:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yo s hp ->
w2n YF<=w2n bs ->
(forall b k,journal_output_regions(YE bs)log bo arr b k ->YS b k bs 80) ->
exists tab,Yxu s hp bs tab(journal_output_regions(YE bs)log bo arr).
Proof.
intros B(top & parts & records & zones & old & fresh & index & Ptr & D & Bl & Tr & Gr & Strong & Rest)Hp Floor Sep.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(YawH s bs _ _ YaC Bl(ltac:(apply in_or_app;right;now left)))
as(r & In & Slot & Width & Stride).
change(Yas r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(_ & Apart).
pose proof(Strong r(in_or_app _ _ _(or_introl In))(or_introl In))as Ready.
assert(Shape:r=YlX(Yv r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YV r(Yv r)88)by(left;auto).
pose proof(proj2(Yc1 s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yv r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yv r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YS in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YF)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yv r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Yd8V s hp(Yv r)(table_arrays_at r)).
- now rewrite <-Shape.
- rewrite <-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.

Theorem YdTf {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx ceiling msg fence first:
system_builder_geometry en bs tx arr buf floor ->
YEB en bo arr oldidx ->
FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
YnG t bo(w2n arr+128)[(56,arr);(64,idx)] ->
YazS t pl rows n bs ->
Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YEc t bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YbO t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor]
(h & key & l & owner & old & H & K & L & Cap & Low & Before & End & Gap & Out & Read)
Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as <-;rewrite J in L;injection L as <-.
destruct Read as(B & _ & Sponge & _ & _ & Apart & _);rewrite Bs in B;injection B as <-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YkXE t bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & Bt & _).
destruct(YkXu t bs pl rows n bo arr tx log buf hp cell directory floor ceiling Bt Scan Hp Sponge Apart)as(tab & R).
exists idx,hp,(YE bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End QYP.

Module QaQ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcg QaR QYP QbNr Qa9 QaT QaO Qar QaI Qaa Qac QQ QT QN Qaf QJ QU Qae QY Qad QaG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yc7y {F}(s:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->
exists hp account storage ac sc,Yo s hp /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
Yaj s tx 16(Yv account) /\Yaj s tx 32(Yv storage) /\
Ybb s hp account /\Ybb s hp storage /\
Yaj s(Yv account)24 ac /\Yaj s(Yv storage)24 sc.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & G & _).
destruct(YawH s tx _ _(Build_record_table 16 20 24 32)Bind ltac:(cbn[tx_rows List.In];tauto))as(a & Ia & SlotA & _).
destruct(YawH s tx _ _(Build_record_table 32 20 24 8)Bind ltac:(cbn[tx_rows List.In];tauto))as(d & Id & SlotD & _).
assert(Ready:forall r,List.In r fresh ->Ybb s hp r).
{ intros r I;apply(proj1(proj1 G r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
exists hp,a,d;eexists;eexists;exact(conj Ptr(conj Ts(conj SlotA(conj SlotD(conj(Ready a Ia)(conj(Ready d Id)
(conj(YeXf s hp a(Ready a Ia))(YeXf s hp d(Ready d Id))))))))).
Qed.
End QaQ2.

Module Qaro.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YLo {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes(s:state 64 F):=
YZ s bs tx msg fence first owns /\YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Lemma Y3s {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes:
Yl t=Yl s ->
YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s ->
YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes t.
Proof.
intros Frame[Tables(hp & segments & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & DirAway & IndexAway)].
split.
- destruct Tables as(h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWJ s t h owns _ Frame Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YWJ s t hp _ _ Frame Group).
all:try exact(Yty s t hp dir segments records zones Frame Dir).
all:try(intros b len Piece;apply DirAway;eapply YvN;[exact Dir|intros p k Q a V;exact(f_equal(fun st=>memory st a)Frame)|exact Piece]).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End Qaro.

Module Qakz.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 QaOB QbT Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yv src).
Hypothesis Dst:Ya start(strlit "dst")(Yv dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:Yas src=Yas dst.
Hypothesis Unique:List.NoDup(map Yv(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition YdxJ(s:state 64 F):=exists h a,
Yo s h /\aligned 3 h /\w2n hp<=w2n h<=w2n Yy /\
YdC s h owns(pre++Ydt dst a::post) /\
(Ydt dst a=dst \/ w2n hp<=w2n(array_keys a)) /\
forall b n x,Ymx owns(pre++post)b n ->YA b n x ->memory s x=memory start x.
Lemma YiWQ s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->YdxJ(Yl s) ->YdxJ(Yl t).
Proof.
intros At Run(h & a & H & A & (Low & Hi) & Group & Origin & Same).
change(YdC s h owns(pre++Ydt dst a::post))in Group.
assert(Inside:List.In src(pre++Ydt dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(YcR0 s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ydnd initial start s(Yv src)(Yv dst)_(proj1 M)Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
assert(ND:List.NoDup(map Yv(pre++Ydt dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
assert(Older:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h).
{ intros b n O;specialize(Bounds b n O);lia. }
assert(KeyWords:forall x,Yct key(Yas(Ydt dst a))x ->
exists b n,Ymx owns(pre++post)b n /\YA b n x).
{ change(Yas(Ydt dst a))with(Yas dst);rewrite <-Width.
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell]. }
assert(KeyFit:w2n key+Yas(Ydt dst a)<=dimword 64).
{ change(Yas(Ydt dst a))with(Yas dst);rewrite <-Width;exact Fit. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Ms.
destruct(Yapa s t h owns pre(Ydt dst a)post key value rv Group ND Older KeyWords KeyFit
H A Hi Ms T K V Run)as(stop & new & P & Al & Span & Kept & Keep).
pose proof(Yews s t h stop owns pre(Ydt dst a)post new key value rv
Group ND Older KeyWords KeyFit H A Hi Ms T K V Run Kept)as Provenance.
change(Ydt dst new=Ydt dst a \/w2n h<=w2n(array_keys new))in Provenance.
assert(NewOrigin:Ydt dst new=dst \/w2n hp<=w2n(array_keys new)).
{ destruct Provenance as[Unchanged|Fresh];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite Unchanged|].
right;apply(f_equal table_arrays_at)in Unchanged;change(new=a)in Unchanged;now rewrite Unchanged. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|split;[exact NewOrigin|]]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem YdxH t rv:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdC start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->YdxJ t.
Proof.
intros H A Hi G Run;apply(YbAB start YdxJ(YN _ _(proj1 M)_ _ Root)YiWQ t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|split;[left;destruct dst;reflexivity|intros;reflexivity]]]]].
Qed.
End Union.
End Qakz.

Module QCf.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Definition YlFF:=Eval vm_compute in call_closure 5000[] [strlit "htab_union_into"].
Definition YaSq(f:funname):=existsb(fun g=>bool_decide(g=f))YlFF.
Example direct_union_globals:forallb(fun key=>forallb(Qah.entry_ok key YaSq)(functions guestAst) &&
keeps_key key YaSq union_body)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbFK {F}(s t:state 64 F)rv:
code s=Yi ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key In;pose proof direct_union_globals as All;rewrite forallb_forall in All;specialize(All key In).
apply Bool.andb_true_iff in All as[Closed Stable];exact(Yao _ _ Closed(_,s)C Stable _ _ Run).
Qed.

Theorem Yhws {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached QG.entry_call initial union_body s ->
YaV s bs pl rows n bo arr tx log builder ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->YA b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->Yj s tx off=Word tab ->Yj t tab 24=Yj s tab 24.
Proof.
intros owns M At(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes D S Dst Src Run.
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Yf38 initial s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer
ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->Yj s tx off=Word tab ->Yj t tab 24=Yj s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec & <- & Member).
destruct(Ybg s tx _ _ spec Tx Member)as(xs & peer & ys & Seq & ((_ & Slot) & _)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YV peer(Yv peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(Yc1 s hp peer _ _(proj1(proj1 Group peer Inside))Seg))as B.
unfold Yj;apply(Keep(Yv peer)88);[right;exists peer;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YbFK s t ret(YN _ _(proj1 M)_ _ At)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(YbxC pre item(post++fresh)a)as Same;rewrite <-ListEq in Same.
destruct(Ya9T old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End QCf.

Module QYu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).

Example union_preserves_directory_name:
forallb(Qah.entry_ok(strlit "bal_accounts")YaSq)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")YaSq body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YiWO {F}(initial s t:state 64 F)hp owns pre dst post src directory segments records zones rv:
mapped initial ->reached QG.entry_call initial body s ->
Ya s(strlit "src")(Yv src) ->Ya s(strlit "dst")(Yv dst) ->
List.In src(pre++post) ->Yas src=Yas dst ->List.NoDup(map Yv(pre++dst::post)) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
YcF s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
YdC s hp owns(pre++dst::post) ->
(forall r,List.In r(pre++dst::post) ->Ytz segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yvu segments hp top in
Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
YcF t top directory more records zones /\YoA hp segments records zones more records zones /\
YdC t top owns(pre++Ydt dst arrays::post) /\
(forall r,List.In r(pre++Ydt dst arrays::post) ->Ytz more records zones r) /\
(forall b len a,Ymx owns(pre++post)b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit G Sep Run.
set(extra:=Yea s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YdC s hp protected(pre++dst::post)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(YA7 s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YmL s hp directory segments records zones Dir b len Piece)]. }
destruct(YdxH initial s hp protected pre dst post src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit WithDirectory Run)as(top & arrays & Ptr & A & Span & Final & Origin & Keep).
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,Yvu;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YoN s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+ exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name)_ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[|split]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+ intros r In;pose proof(proj1(proj1 Final r In))as Ready.
apply in_app_or in In as[Earlier|[<-|Later]].
* exact(YXd s t hp top directory segments records zones r r Dir
(Sep r(in_or_app _ _ _(or_introl Earlier)))Ready eq_refl(or_introl eq_refl)).
* exact(YXd s t hp top directory segments records zones dst(Ydt dst arrays)Dir
(Sep dst ltac:(apply in_or_app;right;left;reflexivity))Ready eq_refl Origin).
* exact(YXd s t hp top directory segments records zones r r Dir
(Sep r ltac:(apply in_or_app;right;right;exact Later))Ready eq_refl(or_introl eq_refl)).
+ intros b len a[O|PeerRow]Cell.
* exact(Keep b len a(or_introl(or_introl O))Cell).
* exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End QYu.

Module Q8e.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qar QaG Qk2 Qa4 QalO Qhy Qcb Qbf QbT Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Open Scope N_scope.
Theorem YcUu {F}(s t:state 64 F)hp owns r rows key value ret:
Yay s hp r ->YcS s hp owns(r::rows) ->(forall q,List.In q rows ->Yv r<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct key(Yas r)cell ->exists b n,Ymx owns rows b n /\YA b n cell) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
(Ydt r new=r \/w2n hp<=w2n(array_keys new)) /\Yay t stop(Ydt r new) /\YcS t stop owns(Ydt r new::rows) /\
forall b n a,Ymx owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros(Base & Width & Wide & Rep)(Items & Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:Yat(Ymx owns rows)r).
{ intros b n c k[O|(q & In & S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ymx owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(Ycu _ _ _ _ _ _ R B Str b n Seg). }
destruct(YeBk s t hp(Yv r)(Yas r)(table_stride r)(table_lanes r)(table_arrays_at r)(Ymx owns rows)key value ret
Rep(proj1(YeZ _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop & a & P & Al & Span & New & S & Frame).
set(fresh:=Ydt r a).
assert(Apart:Yat(Ymx owns rows)fresh)by(apply(proj2(YeZ _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Strong:Yay t stop fresh)by(exact(conj Base(conj Width(conj Wide New)))).
pose proof(YdWH s t hp stop r fresh(Ymx owns rows)key value ret(conj Base(conj Width(conj Wide Rep)))Strong eq_refl Full Safe Query Fit H Ah Hi M T K V Run)as Origin.
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+ split;[exact(YaO t stop fresh Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Ylh s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Q8e.

Module Qajq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Parameters.
Import QmB Qdp QaG Qe0 Qar Qc9 QbT Qbd QaI QZ Qae Qd0 Qaq Qa4 QY QU.
Open Scope N_scope.
Theorem YjUg {F} (s:state 64 F)src keys nodes ord size stride lanes cap pos
(owns:word 64 -> N ->Prop):
YdP s src keys nodes ord pos size stride cap ->
(forall i,w2n i<w2n pos ->exists leaf,memory s(Ye8 ord i)=Word leaf /\w2n leaf<=cap) ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys((cap+1)*stride) ->owns ord((cap+1)*8) ->
YbQv src size owns s.
Proof.
intros Lay Rows Al Step Header KeyArray OrdArray.
destruct Lay as((NR & ORoom & Fit) & Tab & Nodes & Pc & Small & _ & Str & Ks & _ & Count & Order).
change(w2n Yy)with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->Yaj s src off v ->Yaj t src off v).
{ intros off v B[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same src 88 _ Header);[exact V|]].
unfold YA;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In)as(leaf & Read & Valid).
exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord((cap+1)*8)_ OrdArray);[exact Read|].
unfold YA,Ye8;rewrite <-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq by
(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YbOW keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64)with 18446744073709551616;lia))as(End & Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.

Theorem YczF {F}(s:state 64 F)hp r:
Ybb s hp r ->YbQv(Yv r)(Yas r)(YV r)s.
Proof.
destruct r as[src size lanes[ks ns ord half]].
intros(_ & _ & _ & _ & Al & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & Nx & Live & Shape).
apply(YjUg s src ks ns ord size(8*lanes)lanes(2*half)pos _ Lay);[|exact Al|reflexivity|left;auto|right;left;auto|right;right;right;auto].
intros i I;destruct Shape as[(-> & _)|(_ & root & tag & Index & _)].
- change(w2n i<0)in I;lia.
- destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows i I)as(leaf & Read & L);exists leaf;split;[exact Read|exact(N.le_trans _ _ _(N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))].
Qed.
End Qajq.

Module QUb.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Q8e Qajq QaG QzJ.
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yv src).
Hypothesis Dst:Ya start(strlit "dst")(Yv dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yas src=Yas dst.
Hypothesis Unique:forall q,List.In q rows ->Yv dst<>Yv q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition YbC3(s:state 64 F):=exists h a,
Yo s h /\aligned 3 h /\w2n hp<=w2n h<=w2n Yy /\
(Ydt dst a=dst \/w2n hp<=w2n(array_keys a)) /\Yay s h(Ydt dst a) /\YcS s h owns(Ydt dst a::rows) /\
forall b n x,Ymx owns rows b n ->YA b n x ->memory s x=memory start x.
Lemma YedN s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->YbC3(Yl s) ->YbC3(Yl t).
Proof.
intros At Run(h & a & H & A & (Low & Hi) & Origin & Strong & Group & Same).
apply(YWJ(Yl s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src(or_intror Peer)))as Ready.
pose proof(YczF s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ydnd initial start s(Yv src)(Yv dst)_(proj1 M)Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
destruct(YcUu s t h owns(Ydt dst a)rows key value rv Strong Group Unique
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(Yas(Ydt dst a))with(Yas dst);rewrite <-Width;
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(Yas(Ydt dst a))with(Yas dst);rewrite <-Width;exact Fit)
H A Hi(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))T K V Run)as(stop & new & P & Al & Span & Provenance & NewReady & Kept & Keep).
assert(NewOrigin:Ydt dst new=dst \/w2n hp<=w2n(array_keys new)).
{ change(Ydt dst new=Ydt dst a \/w2n h<=w2n(array_keys new))in Provenance.
destruct Provenance as[E|Above];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite E|right;apply(f_equal table_arrays_at)in E;change(new=a)in E;now rewrite E]. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact NewOrigin|split;[exact NewReady|split;[|]]]]]].
- exact(YWJ t(Yl t)stop owns _ eq_refl Kept).
-
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem Ydj2 t rv:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yay start hp dst ->YcS start hp owns(dst::rows) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->YbC3 t.
Proof.
intros H A Hi Strong G Run.
assert(Seed:YbC3(Yl start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YWJ start(Yl start)hp owns _ eq_refl G). }
destruct(YbAB start YbC3(YN _ _(proj1 M)_ _ Root)YedN t rv Run Seed)
as(top & arr & Ptr & Al & Span & Origin & Ready & Group & Same).
exists top,arr;exact(conj Ptr(conj Al(conj Span(conj Origin(conj Ready(conj(YWJ(Yl t)t top owns _ eq_refl Group)Same)))))).
Qed.
End Union.
End QUb.

Module QuG.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Q8e Qajq QaG QzJ.
Import QUb.
Lemma Yz2 {F}(s:state 64 F)hp owns(xs ys:list table_instance):
(forall r,List.In r ys ->List.In r xs) ->YcS s hp owns xs ->YcS s hp owns ys.
Proof.
intros Included(Rows & Pairs);split;[intros r I;exact(Rows r(Included r I))|].
intros r q Ir Iq Ne;exact(Pairs r q(Included r Ir)(Included q Iq)Ne).
Qed.
Theorem YeJY {F}(initial s t:state 64 F)hp owns pre dst post src rv:
mapped initial ->reached QG.entry_call initial union_body s ->
Ya s(strlit "src")(Yv src) ->Ya s(strlit "dst")(Yv dst) ->
List.In src(pre++post) ->Yas src=Yas dst ->List.NoDup(map Yv(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yay s hp dst ->
YcS s hp owns(pre++dst::post) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(Ydt dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
Yay t top(Ydt dst arrays) /\YcS t top owns(pre++Ydt dst arrays::post) /\
forall b len x,Ymx owns(pre++post)b len ->YA b len x ->memory t x=memory s x.
Proof.
intros M R S D Src Width ND Bounds H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yv dst<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv post)(Yv dst)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(Ydj2 initial s hp owns dst(pre++post)src M R S D Src Width Ne Bounds t rv H Al Max Ready Group Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(Yz2 t top owns _ _(fun r=>proj1(middle_members pre post(Ydt dst arrays)r))Rows).
Qed.
End QuG.

Module Qa8h.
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
Theorem YhNQ {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
forall b len x,owns b len ->YA b len x ->memory t x=memory s x.
Proof.
intros owns M At(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _)Bin Tin Width D S ArgD ArgS Run.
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
destruct(YeJY initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)
Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YbFK s t ret(YN _ _(proj1 M)_ _ At)Run)as Gl.
exists top,(pre++Ydt target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YSN t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[left;left;left;left;auto|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[left;left;right;auto|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[left;right;auto|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* assert(After:((pre++Ydt target arrays::post)++fresh)++warm=pre++Ydt target arrays::tail)by(unfold tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qa8h.

Module Q6U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).

Import QYu QUb QaG.
Theorem YeJ2 {F}(initial s t:state 64 F)hp owns dst rows src directory segments records zones rv:
mapped initial ->reached QG.entry_call initial body s ->
Ya s(strlit "src")(Yv src) ->Ya s(strlit "dst")(Yv dst) ->
List.In src rows ->Yas src=Yas dst ->(forall q,List.In q rows ->Yv dst<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
YcF s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yay s hp dst ->YcS s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Ytz segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yvu segments hp top in
Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
YcF t top directory more records zones /\YoA hp segments records zones more records zones /\
Yay t top(Ydt dst arrays) /\YcS t top owns(Ydt dst arrays::rows) /\
(forall r,List.In r(Ydt dst arrays::rows) ->Ytz more records zones r) /\
(forall b len a,Yea s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Ymx owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yea s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcS s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(YA7 s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YmL s hp directory segments records zones Dir b len Piece)]. }
destruct(Ydj2 initial s hp protected dst rows src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit Strong WithDirectory Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,Yvu;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YoN s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+ exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name)_ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+ intros r[<-|In].
* exact(YXd s t hp top directory segments records zones dst(Ydt dst arrays)Dir
(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
* intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
* exact(Keep b len a(or_introl(or_introl O))Cell).
* exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Q6U.

Module QFv.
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

Example union_preserves_builder_index:
forallb(Qah.entry_ok(Yae false)YaSq)(functions guestAst)=true /\
keeps_key(Yae false)YaSq union_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YcTX {F}(initial s t:state 64 F)hp bs pl rows n bo arr tx log builder buf br tr dst src ret
directory segments records zones:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached QG.entry_call initial union_body s ->
YaV s bs pl rows n bo arr tx log builder ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YcF t top directory more records zones /\
YaV t bs pl rows n bo arr tx log builder /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\
Yp3 t bs pl rows n bo arr tx log builder buf more records zones /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros owns M At(h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Dir(bx & by_ & BR & TR & GR & SX)IX Bin Tin Sizes D S Dst Src Run.
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H' in H;injection H as <-.
destruct(Ypk s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog).
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YdC s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Apart).
split;[exact Ready|intros b len p bytes[O|IndexPart]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold YS in Away|-*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }

destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique,SX.
destruct(YiWO initial s t hp extended pre item(post++fresh)other directory segments records zones ret
M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique ExtBounds Dir Al Limit WithIndex SX Run)
as(stop & arrays & Ptr & Align & Span & FinalDir & Growth & WideGroup & Sep & Keep).
set(more:=Yvu segments hp stop)in *.
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a(or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
pose proof(YbFK s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(YbxC pre item(post++fresh)arrays)as Same;rewrite <-ListEq in Same.
destruct(Ya9T old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
assert(B':List.Forall2(YaP t bs)(block_rows++[YaC])old').
{ refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(YaP t tx)tx_rows fresh').
{ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
rewrite NewList in WideGroup,Sep.
assert(Group':YdC t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready & Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes(or_introl O)R)). }
assert(ND:List.NoDup(map Yv(old'++fresh'))).
{ rewrite <-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:YaV t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':Yay t stop index).
{ destruct IndexReady as(Lo & Width & Wide & Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(Yfr s t hp stop _ _ _(table_lanes index)_ Live(proj1 Span)Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(IndexName':FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv index))).
{ rewrite(Yao _ _(proj1 union_preserves_builder_index)(union_body,s)Code(proj2 union_preserves_builder_index)_ _ Run).
exact IndexName. }
exists stop,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact FinalDir|split;[exact Active|split]]]].
- exists old',fresh';exact(conj B'(conj T'(conj Group' Sep))).
- split;[|exact W].
intros top xs ys Ht Bx Tx' Gx;unfold Yo in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
destruct(Ypk t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|]]]]]].
+ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
* exact(IndexApart b len p bytes(or_introl Prefix)Part).
* exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
* pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R)as A.
unfold YS in *;tauto.
+ exact(YXd s t hp stop directory segments records zones index index Dir IndexCatalog IndexReady' eq_refl(or_introl eq_refl)).
Qed.
End QFv.

Module Qa8i.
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
Theorem YjIn {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial union_body s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
YxM t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M At(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeJ2 initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YSN t bs _ pre item post arrays);rewrite <-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-Slot;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(Yao _ _(proj1 union_preserves_builder_index)(union_body,s)(YN _ _(proj1 M)_ _ At)(proj2 union_preserves_builder_index)_ _ Run);exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** destruct Regions as(B & T & C & K & S0).
assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[intros b len Q;apply DirGap;exact(YvN s t hp top directory parts more records zones Dir(fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qa8i.

Module QV1.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QCf QUs QWS QKU.
Lemma YaIu off:List.In off[24;8;40;16;48] ->
exists br tr,List.In br block_rows /\List.In tr tx_rows /\record_offset br=off /\record_offset tr=off /\record_key_size br=record_key_size tr.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exists(Build_record_table 24 52 56 128),(Build_record_table 24 52 56 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 8 20 24 128),(Build_record_table 8 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 40 52 56 32),(Build_record_table 40 52 56 8);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 16 20 24 128),(Build_record_table 16 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 48 32 32 32),(Build_record_table 48 32 32 8);cbn[block_rows tx_rows List.In];tauto.
Qed.
Theorem Yfnn {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder cell storage off:
mapped initial ->reached QG.entry_call initial(YLO off)s ->
List.In off[24;8;40;16;48] ->YaV s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->Yaj s tx 32 storage ->Yj s storage 24=Word(n2w 0) ->
evaluate(YLO off,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\Yaj t tx 32 storage /\
Yj t storage 24=Word(n2w 0) /\memory t cell=memory s cell.
Proof.
intros M At In G Front Prior Storage Zero Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(YaIu off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
destruct(Yhws initial en end_ bs pl rows n bo arr tx log builder br tr _ _ val M
(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body)as(New & Words & Counts).
assert(Prefix:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybp;right;right;right;right;right;auto).
assert(Old:Yj en tx 32=Word storage)
by(change(Yj(Yl en)tx 32=Word storage);rewrite Entry;exact(proj2 Storage)).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Storage)|].
change(Yj(Yl t)tx 32=Word storage);rewrite Exit;unfold Yj;change(memory end_(tx+n2w 32)%w=Word storage).
rewrite(Words tx 72);[exact Old|right;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split.
+ change(Yj(Yl t)storage 24=Word(n2w 0));rewrite Exit;change(Yj end_ storage 24=Word(n2w 0)).
rewrite(Counts 32 storage ltac:(vm_compute;tauto)Old);change(Yj(Yl en)storage 24=Word(n2w 0));rewrite Entry;exact Zero.
+ change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QV1.

Module Qbpe.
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
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Theorem YaAP {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(YLO off)s ->List.In off[24;8;40;16;48] ->
Inv s ->evaluate(YLO off,s)=(None,t) ->Inv t /\forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(YaIu off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[YaC]))by(apply in_or_app;auto).
destruct(Ybg s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(Ybg s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(Yavf s t off bs tx(Yv source)(Yv target)(YN _ _(proj1 M)_ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(Y3s s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yj en bs(record_offset br)=Word(Yv target))
by(change(Yj(Yl en)bs(record_offset br)=Word(Yv target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yv source))
by(change(Yj(Yl en)tx(record_offset tr)=Word(Yv source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
destruct(YhNQ initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as(Gt & Keep).
pose proof(YjIn initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as Ct.
split;[exact(Y3s end_ t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Exit(conj Gt Ct))|].
assert(P:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YclG en end_ bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End Qbpe.

Module QaEz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcg QiW QzP QKU QeP Qei Qs5 QmM Qac QdF QJ Qaf QN QT QU QQ QG Qaa Qax Qa3 Qbi Qfo Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation builder:=(Yh guestFn_update_builder_from_tx).
Definition scan_readers:=map strlit["htab_item";"htab_get";"memeq";"u256_eq"].
Definition YcXY:=map strlit["htab_new";"htab_set";"htab_union_into"].
Definition Ye4S updates f:=Yvy scan_readers f ||Yvy updates f.


Lemma Ye4J {F} root(s:state 64 F)P updates:
code s=Yi ->YlA root s P(Yvy updates) ->
YlA root s P(Ye4S updates).
Proof.
intros C U site x f args cmd ls rt Here Call Allowed Entry z v Run Prev.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(U site x f args cmd ls rt Here Call Writer Entry z v Run Prev)].
refine(YaTE root s P(Yvy scan_readers)site x f args cmd ls rt C _ Here Call Reader Entry z v Run Prev).
intros fn vs body loc shape Read Lookup en fin rv At Ev Live.
unfold Yvy in Read;apply existsb_exists in Read as(name & In & Eq);apply bool_decide_spec in Eq;subst fn.
assert(Fm:Yl fin=Yl en);[|rewrite Fm;exact Live].
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YIJ(Yh guestFn_htab_item)eq_refl en fin _(YN _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_htab_get);exact(YAJ en fin _(YN _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YZc en fin _(YN _ _ C _ _ At)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YIJ(Yh guestFn_u256_eq)eq_refl en fin _(YN _ _ C _ _ At)Ev).
Qed.
End QaEz.

Module Qamp.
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
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Lemma YcUl :
forallb(fun key=>forallb(entry_ok key YQr)(functions guestAst) &&
keeps_key key YQr(Yh guestFn_htab_new))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yevm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->
Ya s(strlit "key_len")(n2w 32) ->Ya s(strlit "cap")(n2w 8) ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
Inv t /\forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M Gap[Groups Catalog]K C Run.
pose proof Groups as(hp & old & fresh & warm & H & A & Hi & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Yc7y s bs tx msg fence first owns Groups)as(h & r & d & ac & sc & H' & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold Yo in H,H';rewrite H in H';injection H' as <-.
destruct(Ycu s hp _ _ _ _ Rep Base Wide(Yv r)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
destruct(Y4k s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)
as(_ & top & End & Al & Size & New).
pose proof(Yafw s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))YcUl key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yao key _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Own:owns packet bytes)by(right;auto).
split.
- split.
+ refine(YbxO s t bs tx msg fence first hp top owns packet bytes Groups H End Al ltac:(lia)Gap Own _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
+ refine(Yg4A s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes M Catalog H End ltac:(lia)Groups Own Gap _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
- assert(P:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Field;apply(YclG s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R W;apply Keep;pose proof(Bounds b len(or_introl(or_introl(or_introl R))));unfold YA in W;lia.
Qed.
End Qamp.

Module Qbwl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Definition Ydmd {F} root(start:state 64 F) (Post:state 64 F->Prop)pl bo updates:=
forall site caller f args body ls rt z v,lreach root start site caller ->YJ site f args ->
Yvy updates f=true ->entry_call caller f args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->Post caller ->
Post z /\forall a,YgB pl bo a ->memory z a=memory caller a.
Lemma YhWZ {F} root(start orig:state 64 F)Post pl bo updates:
(forall x y,Yl y=Yl x ->Post x ->Post y) ->
Ydmd root start Post pl bo updates ->
YlA root start(fun st=>Post st /\forall a,YgB pl bo a ->memory st a=memory orig a)(Yvy updates).
Proof.
intros Frame W site caller f args body ls rt At Call Allowed Entry z v Run(Layout & Old).
destruct(W site caller f args body ls rt z v At Call Allowed Entry Run(Frame(Yl caller)caller eq_refl Layout))as(Next & Keep).
split;[exact(Frame z(Yl z)eq_refl Next)|intros a Field;exact(eq_trans(Keep a Field)(Old a Field))].
Qed.
End Qbwl.

Module QAH.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Q8e Qajq QaG QzJ.
Import QUb.
Import QuG QbT.
Import QaI QY Qd0.
Definition YhJ {F}(s:state 64 F)tab key:Prop:=
exists i count keys stride ord leaf,Yaj s tab 24 count /\w2n i<w2n count /\
Yaj s tab 32 keys /\Yaj s tab 8 stride /\Yaj s tab 48 ord /\
memory s(Ye8 ord i)=Word leaf /\key=(keys+leaf*stride)%w.
Lemma YbIi {F}(s:state 64 F)hp r key:
Ybb s hp r ->YhJ s(Yv r)key ->
Yb5(Yas r)(YV r)key.
Proof.
intros R(i & count & keys & stride & ord & leaf & (_ & C) & I & (_ & K) & (_ & S) & (_ & O) & L & ->).
destruct(YczF s hp r R s eq_refl(fun _ _ _ _ _=>eq_refl))as(c & (_ & C') & Rows).
rewrite C in C';injection C' as <-.
destruct(Rows i I)as(ks & st & ord' & leaf' & (_ & K') & (_ & S') & (_ & O') & L' & Q).
rewrite K in K';injection K' as <-;rewrite S in S';injection S' as <-;rewrite O in O';injection O' as <-.
rewrite L in L';injection L' as <-;exact Q.
Qed.
Lemma YezZ {F}(s:state 64 F)hp(owns:word 64->N->Prop)peers dst src key:
Ybb s hp src ->List.In src peers ->Yas src=Yas dst ->
YhJ s(Yv src)key ->
Yb5(Yas dst)(Ymx owns peers)key.
Proof.
intros R I <- Row;destruct(YbIi s hp src key R Row)as(Fit & Q).
split;[exact Fit|intros a X;destruct(Q a X)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell]].
Qed.
End QAH.

Module Qara.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Q8e Qajq QaG QzJ.
Import QUb.
Import QuG QbT.
Import QaI QY Qd0.
Import QAH.
Import lemmas.
Import Qbf Qe0 QZ.
Lemma Yb06 {F}(s t:state 64 F)hp r key:
Ybb s hp r ->YhJ s(Yv r)key ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YhJ t(Yv r)key.
Proof.
intros(Base & Width & Wide & Rep)(i & count & keys & stride & ord & j & C & I & K & S & O & L & ->)Dom Keep.
pose proof(Ycu s hp _ _ _ _ Rep Base Wide(Yv r)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Head).
destruct Rep as(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & _).
destruct Lay as((_ & _ & _) & _ & _ & Pc & _ & _ & _ & _ & _ & Count & Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as <-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->Yaj s(Yv r)off v ->Yaj t(Yv r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact V|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia)C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia)K)|split;[exact(Slot 8 _ ltac:(lia)S)|split;[exact(Slot 48 _ ltac:(lia)O)|split;[|reflexivity]]]]]].
rewrite Keep;[exact L|]. unfold Ye8;rewrite Eq,<-(n2w_w2n i)at 1;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panProps.
Import QacU.
End Qara.

Module QbtV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.


Lemma YcUm(table:fmap funname(list(varname*shape)*(prog 64*shape)))f p body(ls:fmap varname(v 64))rt:
FLOOKUP table f=Some([(strlit "key_len",One);(strlit "cap",One)],(p,One)) ->
lookup_code table f[ValWord(n2w 32);ValWord(n2w 8)]=Some(body,(ls,rt)) ->
body=p /\FLOOKUP ls(strlit "key_len")=Some(ValWord(n2w 32)) /\FLOOKUP ls(strlit "cap")=Some(ValWord(n2w 8)).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool;[|discriminate].
intros[= -> <- _];split;[reflexivity|split];vm_compute;reflexivity.
Qed.
End QbtV.

Module QaoN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Definition YVt:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Lemma YjE7 {F}(s t:state 64 F)hp r key:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ybb s hp r ->
YhJ s(Yv r)key ->evaluate(YVt,s)=(None,t) ->
YhJ t(Yv r)key /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\forall name,name<>strlit "binner" ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Proof.
intros M H Fit R Key Run.
destruct(YcW s t(Some(strlit "binner"))_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YcUm _ _ _ _ _ _ D Lookup)as(-> & _).
split.
- change(YhJ(Yl t)(Yv r)key);rewrite Frame.
apply(Yb06 s mid hp r key R Key(proj1(evaluate_invariants _ _ _ _ Body)));exact(Yafw(set_locals ls(dec_clock s))mid hp rv M H Fit Body).
- split;[intros a Bound;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Yafw(set_locals ls(dec_clock s))mid hp rv M H Fit Body a Bound)|].
intros name Ne;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaoN.

Module Qasw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN Qd9 QY QaI QZ.
Definition YaJx:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Lemma YjFl {F}(s t:state 64 F)site args:
lreach(Seq YVt YaJx)s site t ->YJ site(strlit "htab_set")args ->
evaluate(YVt,s)=(None,t).
Proof.
intros R Call;destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
- destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q1 & u1 & Step & _)];[subst site;destruct Call as[Bad _];discriminate Bad|inversion Step].
- destruct(lreach_first _ _ _ _ Tail)as[(_ & Eq)|(q1 & u1 & Step & _)];[subst;assumption|inversion Step].
Qed.
Theorem YjFm {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ybb s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yj s bs 32=Word dst ->Yj s tx 32=Word(Yv r) ->
Ya s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
YhJ s(Yv r)key ->
lreach(Seq YVt YaJx)s site t ->YJ site(strlit "htab_set")args ->
Ya t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
Yj t bs 32=Word dst /\Yj t tx 32=Word(Yv r) /\YhJ t(Yv r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(YjE7 s t hp r key M H Fit R Key(YjFl s t site args At Call))as(Row & Keep & Loc).
split;[unfold Ya;rewrite Loc by discriminate;exact Bind|split;[rewrite Loc by discriminate;exact Item|]].
split;[unfold Yj;rewrite Keep;[exact D|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[unfold Yj;rewrite Keep;[exact S|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact Row].
Qed.
End Qasw.

Module Q2L.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Q8e Qajq QaG QzJ.
Import QUb.
Import QuG QbT.
Theorem YbKg {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.NoDup(map Yv(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall x,Yct key(Yas dst)x ->exists b len,Ymx owns(pre++post)b len /\YA b len x) ->
w2n key+Yas dst<=dimword 64 ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yay s hp dst ->
YcS s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(Ydt dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
Yay t top(Ydt dst arrays) /\YcS t top owns(pre++Ydt dst arrays::post) /\
forall b len x,Ymx owns(pre++post)b len ->YA b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yv dst<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv post)(Yv dst)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YcUu s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(Yz2 t top owns _ _(fun r=>proj1(middle_members pre post(Ydt dst arrays)r))Rows).
Qed.
End Q2L.

Module QH4.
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

Import Qah Qgt.
Lemma YjeD:forallb(fun key=>forallb(entry_ok key YQr)(functions guestAst) && keeps_key key YQr(Yh guestFn_htab_new))[strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yb34 name:prog 64:=Call(Some(Some(Local,name),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Theorem Yakj {F}(s t:state 64 F)name hp owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->
YcS s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(Yb34 name,s)=(None,t) ->
(forall k,k<>name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall k,List.In k[strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\ exists top dst,Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Ya t name hp /\Yv dst=hp /\Yas dst=32 /\table_stride dst=32 /\
Yay t top dst /\(forall r,List.In r peers ->Yv r<>hp) /\
YcS t top owns(dst::peers).
Proof.
intros M H Base Fit Al G Bounds Run.
destruct(YcW s t(Some name)_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(Y4k en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Body)as(-> & top & New).
assert(After:Yyf t hp top 32 32)by(change(Yyf(Yl t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr & A & Span & Empty).
set(spec:=Build_record_table 0 32 32 8).
destruct(YaNF t hp top spec Base ltac:(unfold spec,YMH;vm_compute;intuition congruence)Empty)as(dst & Addr & Size & Stride & Ready).
assert(Older:forall r,List.In r peers ->forall b n,YV r b n ->w2n b+n<=w2n hp).
{ intros r In b n Seg;destruct(proj1(proj1 G r In))as(L & W & Wide & Rep);exact(proj2(proj2(Ycu s hp _ _ _ _ Rep L Wide b n Seg))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:YcS t top owns peers).
{ apply(Yki s t hp top owns peers G ltac:(lia)Dom Byte);intros r b n a I Seg Cell.
change(memory(Yl t)a=memory s a);rewrite Frame;apply(Yafw en mid hp _ M H Fit Body).
pose proof(Older r I b n Seg);unfold YA in Cell;lia. }
split;[intros k Ne;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split.
{ intros k I;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YjeD k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yao _ _ Closed(_,en)(proj1 M)Checked _ _ Body). }
split;[intros x Cell;change(memory(Yl t)x=memory s x);rewrite Frame;exact(Yafw en mid hp _ M H Fit Body x Cell)|].
exists top,dst;refine(conj Ptr(conj A(conj Span(conj _(conj Addr(conj Size(conj Stride(conj Ready(conj _ _))))))))).
- unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros r In Eq;pose proof(Older r In(Yv r)88(or_introl(conj eq_refl eq_refl)))as End;rewrite Eq in End;lia.
- split.
+ intros r[<-|In];[|exact(proj1 Old r In)]. split.
* destruct Ready as(L & W & Wide & Rep);exact(conj L(conj W(conj Wide(YJM _ _ _ _ _ _ Rep)))).
* intros b n c k Owned Seg;pose proof(Yc1 t top dst c k Ready Seg)as Bound;rewrite Addr in Bound;specialize(Bounds b n Owned);left;lia.
+ intros r q[<-|Ir] [<-|Iq]Ne;try contradiction;[| |exact(proj2 Old r q Ir Iq Ne)].
* intros b n c k S Q;pose proof(Older q Iq b n S);pose proof(Yc1 t top dst c k Ready Q)as Bound;rewrite Addr in Bound;left;lia.
* intros b n c k S Q;pose proof(Older r Ir c k Q);pose proof(Yc1 t top dst b n Ready S)as Bound;rewrite Addr in Bound;right;lia.
Qed.
End QH4.
