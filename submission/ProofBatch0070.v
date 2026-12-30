From Candidate Require Import ProofBatch0000 ProofBatch0012 ProofBatch0010 ProofBatch0002 ProofBatch0021 ProofBatch0003 ProofBatch0044 ProofBatch0005 ProofBatch0067 ProofBatch0009 ProofBatch0001 ProofBatch0006 ProofBatch0011 ProofBatch0046 ProofBatch0028 ProofBatch0060 ProofBatch0040 ProofBatch0013 ProofBatch0051 ProofBatch0007 ProofBatch0057 ProofBatch0035 ProofBatch0024 ProofBatch0039 ProofBatch0036 ProofBatch0068 ProofBatch0054 ProofBatch0047 ProofBatch0023 ProofBatch0045 ProofBatch0055 ProofBatch0018 ProofBatch0069 ProofBatch0056 ProofBatch0053 ProofBatch0034 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0025 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0065 ProofBatch0063 ProofBatch0059 ProofBatch0058 ProofBatch0041 ProofBatch0061 ProofBatch0026 ProofBatch0062 ProofBatch0004.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qaug.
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
Import Parameters.
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q6a QcJ QfN Qa0 Q4L Qac Qou QdP QsX Qaqj Qak QY Qlk QsU QaP Qf7 QQ Qad Qaa Qae QaG Qaw Qbc Q4i Qfc Qam QJ Qaf Qdd Q7c QaO Qdr Qbt Qacp Qaql QN9 Qbm Qab Qaqm QeE QdR Q6E Qarz Qas0 QLz QuP QaN.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition YeEx p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(Yl t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YBQ p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t).
Hypothesis Miss:YeEx(Yq3 storage).
Lemma YeEy p q:YBQ p ->falls_through p=true ->YeEx q ->YeEx(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(YaD _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma YeEz retshape args g e:YeEx(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq3 storage))).
Proof.
intros s t rv At K Live Run;destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YP _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yi guestFn_htab_get).
pose proof(Yx2 _ mid val(YP _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by(exact Frame);rewrite Exit.
destruct(Ye7M _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- now rewrite H,Fr.
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.
Theorem YeF0 {F}storage(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):mapped start ->
(forall p s t,YBQ p ->reached(builder_index_body storage)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t)) ->YeEx storage start buf P(Yq3 storage) ->forall t rv,FLOOKUP(globals start)YbC=Some(ValWord buf) ->P(Yl start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->P(Yl t).
Proof.
intros M Key Miss t rv B Live Run.
assert(At:reached(builder_index_body storage)start(builder_index_body storage)start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(YDD _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)YbC=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(P(Yl last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>lazymatch type of Miss with YeEx ?mode _ _ _ _=>assert(Prefix:YeEx mode start buf P q);
[|exact(Prefix en last rv Visit(YaS _ _ _)Live Tail)]end end.
all:repeat first[solve[eapply YeEz;[exact M|exact Miss]]|eapply YeEy;[exact Key|unfold YBQ;auto 6|reflexivity|]].
Qed.
Theorem YeF1 {F}(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):mapped start ->
(forall p s t,YBQ p ->reached(builder_index_body false)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t)) ->YeEx false start buf P(Yq3 false) ->forall t rv,FLOOKUP(globals start)YbC=Some(ValWord buf) ->P(Yl start) ->evaluate(builder_index_body false,start)=(Some(panSem.Return rv),t) ->P(Yl t).
Proof. exact(YeF0 false start buf P). Qed.
End Qaug.
Module Qauh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX QVh.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import QarV Q7c ProtectedGlobal Qdd Qasl QNl QaP.
Lemma YeF2 {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log builder cell pins:YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->YczN builder buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->Y10 pins ->Ya1 s bs pl rows n bo arr tx log builder ->Ywl s tx pins ->evaluate(p,s)=(None,t) ->locals t=locals s/\Ya1 t bs pl rows n bo arr tx log builder/\
(forall a,YE7 tx cell pins a ->memory t a=memory s a).
Proof.
intros Piece M K Low Lo Hi Prior Off G Pins Run.
pose proof G as(hp&xs&ys&H&A&Max&BL&TL&_).
destruct(YLJ s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:Ydo(Ybq bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Loc|split].
- refine(Ye6L s t bs pl rows n bo arr tx log builder hp hp G H _ A ltac:(lia) (Same _) (Same _)Dom Byte _).
+unfold Yo;rewrite Same;exact H.
+intros old fresh B T Gr a[Bound|[Bound|(r&base&len&R&Seg&Cell)]];apply Around.
*unfold YB in Bound;lia.
*unfold YB in Bound;lia.
*destruct(proj1 Gr r R)as(_&Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
unfold YV in Away;unfold YB in Cell;lia.
- assert(Scratch:exists b len,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len/\w2n b<=w2n buf/\w2n buf+64<=w2n b+len)by(exists base0,size0;split;[exact Region|lia]).
intros a Owned;apply Around;exact(proj2(Ye9g s bs pl rows n bo arr tx log builder buf hp cell pins G H Scratch Hi ltac:(lia)Off(fun off tab I=>proj2(proj1(Pins off tab I)))a Owned)).
Qed.
End Qauh.
Module Qaui.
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
Import Qav QX8 QZq QY9 QeE Qxz QLz Qcy Qaug Qauh QHq Qasu Qasr Qas Qar.
Import alignment.
Import Parameters.
Definition YeF3 {F}(en:state 64 F)bs pl rows n bo arr tx log builder:=
(forall u,reached index_body en(Yq3 false)u ->exists item finish aw i addr value,Ya u(strlit "addr")addr/\YeCd item u bs pl rows n bo arr tx log builder aw/\
Ya item(strlit "t")aw/\Ya item(strlit "ordinal")i/\
evaluate(Yi guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish)).
End Qaui.
Module Qauj.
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
Import QauC Qato Qq7 Qfd Qdh Qhz Qoh QgJ QTx.
Lemma YeF4 {F}(s t:state 64 F)p hp directory segments records zones buf bs pl rows n bo arr tx log:let builder:=BuilderKeyBuffer buf in
YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->YcM s hp directory segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->YwU segments buf 64 ->YeBw records zones buf 64 ->evaluate(p,s)=(None,t) ->YcM t hp directory segments records zones/\
YlB t hp bs pl rows n bo arr tx log builder segments records zones/\YLj s t bs pl rows n bo arr tx log builder.
Proof.
intros builder Piece M Key Low High TxFit Dir Snap Covered(RecordsAway&ListsAway)Run.
destruct(YLJ s t buf p Piece(proj1 M)Key ltac:(pose proof(w2n_lt hp);lia)Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Same;exact(proj1 Dir)).
destruct(YeBh s t hp hp directory segments segments records zones(fun b len=>b=buf/\len=64)Dir M Dom Byte Ptr(N.le_refl _) (or_introl eq_refl) (Same _)ltac:(intros a Bound Out;apply Around;exact(Out buf 64(conj eq_refl eq_refl)))ltac:(intros b len(-> & ->);exact Covered)ltac:(intros ad b len R(-> & ->);exact(RecordsAway ad R))ltac:(intros ad k b len z cap A Z(-> & ->);exact(ListsAway ad k b len A Z)))as(Final&Grow).
split;[exact Final|].
refine(YeDk s t hp hp bs pl rows n bo arr tx log builder segments records zones segments records zones Snap Grow(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Bound;unfold YB in Bound;apply Around;lia].
- split;[exact Dom|intros a Bound;unfold YB in Bound;apply Around;lia].
- intros old fresh B Y Gr r b len a In Seg Bound.
assert(Reservation:Ydo(Ybq bs pl rows n log bo arr builder tx)tx buf 64).
{ left;unfold Ybq,builder;cbn[Ypr Yp6].
right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(proj2(proj1 Gr r In)buf 64 b len Reservation Seg)as Away.
unfold YV in Away;unfold YB in Bound;apply Around;lia.
Qed.
End Qauj.
Module Qauk.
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
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl Qau2 QHq Qcj Qau6 Qfd Qdh Qhz QkB Qig QXQ QauE QTx.
Theorem YeF5 {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder addr ret keybuf:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->YcM s hp directory segments records zones ->YqP s bs pl rows n bo arr tx log builder keybuf segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\
YcM t top directory more records zones/\YlB t top bs pl rows n bo arr tx log builder more records zones/\
YqP t bs pl rows n bo arr tx log builder keybuf more records zones/\YLj s t bs pl rows n bo arr tx log builder.
Proof.
intros M G Dir Index Snapshot Addr Fit Query Run.
pose proof G as(front&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as<-.
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old row Block Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Q:Ywt en bs pl rows n bo arr tx log builder addr 20)by(change(Ywt(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(De:YcM en hp directory segments records zones)by(exact(Yuc s en hp directory segments records zones Entry Dir)).
assert(Snap:YlB en hp bs pl rows n bo arr tx log builder segments records zones)by(change(YlB(Yl en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot).
destruct(Snap)as(os&fs&B&Y&Group&Sep).
assert(Cover:forall h xs ys,List.Forall2(YaR en bs)(block_rows++[YaF])xs ->List.Forall2(YaR en tx)tx_rows ys ->YdQ en h(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(xs++ys) ->forall x,Ycz addr(record_key_size row)x ->exists b len,
(Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\Yx q<>Yx item/\YZ q b len) /\YB b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q&b&len&InQ&Seg&Cell).
assert(Gr0:YdQ en hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh))by(change(YdQ(Yl en)hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(YaR en bs)(block_rows++[YaF])old)by(change(List.Forall2(YaR(Yl en)bs)(block_rows++[YaF])old);rewrite Entry;exact Block).
assert(T0:List.Forall2(YaR en tx)tx_rows fresh)by(change(List.Forall2(YaR(Yl en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(Yp3 en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique).
apply in_or_app;right;rewrite<-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
destruct(YeDa en fin hp directory segments records zones bs pl rows n bo arr tx log builder true row(Yx item)addr(n2w 1)rv De Ge Member Se Me T K V Fit Cover
ltac:(intros xs ys B' Y' Gr';destruct(Yp3 en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep)Body)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(Yuc fin t top directory more records zones Exit Final)|split]]].
- change(YlB(Yl t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- split.
2:{ intros r Present;change(YTb(Yl t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
- change(YTb(Yl en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
- assert(InR:List.In r fresh)by(exact(YeBy s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)).
intro E;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique).
apply in_or_app;right;rewrite<-E;apply in_map;apply in_or_app;right;exact InR. }
refine(YeDo fin t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(YeDs en fin bs pl rows n bo arr tx log builder true row(Yx item)addr(n2w 1)rv keybuf segments more records zones
Ge Member Se Me T K V Fit Cover _(proj1 Progress)Body).
exact(YeDo s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index).
Qed.
End Qauk.
Module QsO.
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
Import QgN QauC Qfd Qdh Qhz Qjs QdW Qar.
Example witness_accounts_key:forallb(Qag.entry_ok(strlit "bal_accounts")YqG)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")YqG after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QTx.
Theorem YeF6 input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->YcM en hp directory segments records zones ->YlB en hp bs pl rows n bo arr tx log builder segments records zones ->
(forall b len,Yen en hp directory segments records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists top,w2n hp<=w2n top/\YcM last top directory segments records zones/\
YlB last top bs pl rows n bo arr tx log builder segments records zones/\YLj en last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Dir Snap Geo Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj1 Me)as C.
pose proof G as(h&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yo in Hp;rewrite(proj1 Dir)in Hp;injection Hp as<-.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjW en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)Hi)))Run)as(top&Ptr&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[lia|split].
- refine(Yps en last hp top directory segments segments records zones Dir Me Dom Byte Ptr(proj1 Grow) (or_introl eq_refl)
(Yar _ _(proj1 witness_accounts_key)(after_block_read,en)C(proj2 witness_accounts_key)_ _ Run)_).
intros b len Piece a Cell;destruct(Geo b len Piece)as(NibFit&Old).
pose proof(Ynk en hp directory segments records zones Dir b len Piece)as(_&_&End).
unfold YB in Cell;apply Keep;lia.
- refine(YeDk en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap(Y26 _ _ _ _) (proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
+split;[exact Dom|intros a Cell;unfold YB in Cell;apply Keep;lia].
+split;[exact Dom|intros a Cell;unfold YB in Cell;apply Keep;lia].
+intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready&Apart).
destruct(Yde en hp r b len Ready Seg)as(Lo&End).
assert(Prefix:YV(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Seg]. }
unfold YV in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YB in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base&_);unfold sourceBase in Base;lia.
Qed.
End QsO.
Module QCn.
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
Import QgN Qatz QHq QbP.
Example witness_preserves_index:forallb(Qag.entry_ok(Yag false)YqG)(functions guestAst)=true/\keeps_key(Yag false)YqG after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeF7 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->YEh en bs pl rows n bo arr tx log builder buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YEh last bs pl rows n bo arr tx log builder buf.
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
apply(YeDO en last bs pl rows n bo arr tx log builder hp next buf G Hp H Align Span);try assumption.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- exact(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End QCn.
Module QsG.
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
Import QHq Qcj QbP Qk4 Qig QCn.
Lemma YeF8 {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya1 en bs pl rows n bo arr tx log builder ->Yo en hp ->Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->YqP en bs pl rows n bo arr tx log builder buf segments records zones ->YqP last bs pl rows n bo arr tx log builder buf segments records zones.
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
Theorem YeF9 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->YqP en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YqP last bs pl rows n bo arr tx log builder buf segments records zones.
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
apply(YeF8 en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- apply Gl;unfold YwN;cbn[List.map List.In];tauto.
- exact(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End QsG.
Module Qaul.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QVh.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qauk QsO Qd8 QkB Qdh Qfd Qhz QdW Qig QsG QXQ QTx.
Theorem YeFA input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib(cell:word64)pins lower rv hp directory segments records zones floor keybuf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y10 pins ->Ya1 s bs pl rows n bo arr tx log builder ->Ywl s tx pins ->YcM s hp directory segments records zones ->YqP s bs pl rows n bo arr tx log builder keybuf segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder addr 20 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\
YcM t top directory more records zones/\YlB t top bs pl rows n bo arr tx log builder more records zones/\
YqP t bs pl rows n bo arr tx log builder keybuf more records zones/\YLj s t bs pl rows n bo arr tx log builder.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Dir Index Snap HeapFloor DirectoryNib DirectorySponge Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cs.
destruct(Ypq block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- exists hp,segments;split;[lia|split;[apply Y26|]].
split.
+exact(Yuc s t hp directory segments records zones Fr Dir).
+split.
*change(YlB(Yl t)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Fr;exact Snap.
*split.
-- exact(YeDo s t bs pl rows n bo arr tx log builder keybuf segments records zones Fr Index).
-- exact(YeC4 s t bs pl rows n bo arr tx log builder Fr).
- assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Ywt en bs pl rows n bo arr tx log builder addr 20)by(change(Ywt(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(YeCW en fin bs pl rows n bo arr tx log builder addr cell pins val Me Ge Low Prior Off
ltac:(change(Ywl(Yl en)tx pins);rewrite Eq;exact Pin)Arg Fit Q Mark)as(New&Keep).
assert(Gb:Ya1 before bs pl rows n bo arr tx log builder)by(change(Ya1(Yl before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
destruct(YeF5 en fin hp directory segments records zones bs pl rows n bo arr tx log builder addr val keybuf Me Ge(Yuc s en hp directory segments records zones Eq Dir)
(YeDo s en bs pl rows n bo arr tx log builder keybuf segments records zones Eq Index)ltac:(change(YlB(Yl en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Eq;exact Snap)Arg Fit Q Mark)as(mid&more&Grow&Progress&Mid&Snapshot&MidIndex&MarkWrite).
assert(MidDir:YcM before mid directory more records zones)by(exact(Yuc fin before mid directory more records zones Back Mid)).
assert(MidSnap:YlB before mid bs pl rows n bo arr tx log builder more records zones)by(change(YlB(Yl before)mid bs pl rows n bo arr tx log builder more records zones);rewrite Back;exact Snapshot).
pose proof(Yn _ _ _ _ _ _ At Reach)as A;pose proof(Yn _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib))by(rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaO _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
assert(Geo:forall b len,Yen before mid directory more records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yu2 before mid directory more records zones floor(proj2(proj2(proj2(proj2(proj2 MidDir)))))HeapFloor b len Piece);lia. }
destruct(YeF6 input ctxt s0 k before last lower mid directory more records zones bs pl rows n bo arr tx log builder nib rv
D Full Nb ltac:(lia)U P Gb ltac:(lia)MidDir MidSnap Geo Read Time)as(top&End&Final&Tables&WitnessWrite).
exists top,more;split;[lia|split;[exact Progress|split]].
+exact(Yuc last t top directory more records zones Exit Final).
+split.
*change(YlB(Yl t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
*split.
-- refine(YeDo last t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(YeF9 input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv keybuf more records zones
D Full Nb ltac:(lia)U P Gb _ ltac:(lia)Read Time).
exact(YeDo fin before bs pl rows n bo arr tx log builder keybuf more records zones Back MidIndex).
-- intros r Present;apply(YeC4 last t bs pl rows n bo arr tx log builder Exit).
apply WitnessWrite,(YeC4 fin before bs pl rows n bo arr tx log builder Back),MarkWrite.
exact(YeC4 s en bs pl rows n bo arr tx log builder Eq r Present).
Qed.
End Qaul.
Module Qaum.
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
Import Qav QX8 QZq QY9 QeE Qxz QLz Qcy Qaug Qauh QHq Qasu Qasr Qas Qar.
Import alignment.
Import Parameters.
Import Qaui Qauj Qaul Qig QXQ QkB Qdh Qfd Qhz Qep Qd8 QTx Q7c Qaql.
Theorem YeFB input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor(I:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y10 pins ->Ya1 s bs pl rows n bo arr tx log builder ->Ywl s tx pins ->YqP s bs pl rows n bo arr tx log builder buf segments records zones ->YcM s hp directory segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeF3 s bs pl rows n bo arr tx log builder ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->I(Yl s) ->
(forall p x y,YBQ p ->mapped x ->Ya x(strlit "kb")buf ->Ya1 x bs pl rows n bo arr tx log builder ->evaluate(p,x)=(None,y) ->I(Yl x) ->I(Yl y)) ->
(forall x y addr val,reached index_body s block_lookup_tail x ->Ya1 x bs pl rows n bo arr tx log builder ->Ya x(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt x bs pl rows n bo arr tx log builder addr 20 ->evaluate(block_lookup_tail,x)=(Some(panSem.Return val),y) ->I(Yl x) ->I(Yl y)) ->
(forall x y val,reached index_body s(YhH false)x ->Ya x(strlit "kb")buf ->Ya1 x bs pl rows n bo arr tx log builder ->YEh x bs pl rows n bo arr tx log builder buf ->evaluate(YhH false,x)=(Some(panSem.Return val),y) ->I(Yl x) ->I(Yl y)) ->I(Yl t) /\exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\
Ya1 t bs pl rows n bo arr tx log builder/\
YqP t bs pl rows n bo arr tx log builder buf more records zones/\
YcM t top directory more records zones/\
YlB t top bs pl rows n bo arr tx log builder more records zones/\
(forall a,YE7 tx cell pins a ->memory t a=memory s a) /\YLj s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut InitialI KeyI ReadI AllocI.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)by(intros[];reflexivity).
set(Pred:=fun x:state 64 HostMemory.HostMemory=>I x/\exists h more,w2n hp<=w2n h/\
Ypc hp segments records zones more records zones/\
Ya1 x bs pl rows n bo arr tx log builder/\
YqP x bs pl rows n bo arr tx log builder buf more records zones/\
Ywl x tx pins/\YcM x h directory more records zones/\
YlB x h bs pl rows n bo arr tx log builder more records zones/\
Ycx more records zones buf 64/\
(forall a,YE7 tx cell pins a ->memory x a=memory s a) /\YLj s x bs pl rows n bo arr tx log builder).
assert(Initial:Pred(Yl s)).
{ split;[exact InitialI|exists hp,segments];split;[lia|split;[apply Y26|]].
split;[exact G|split;[exact Index|split;[exact Pin|split;[|split;[exact Snap|split;[exact BufOwned|split;[intros;reflexivity|intros r Present;exact Present]]]]]]].
exact(Yuc s(Yl s)hp directory segments records zones(FrameId s)Dir). }
assert(Result:Pred(Yl t)).
{ refine(YeF1 s buf Pred Ms _ _ t rv KB Initial Run).
- intros p x y Piece At Key Do(Ix0&h&more&Larger&Grow&Gu&Ix&Pu&DirX&SnapX&Owned&Previous&Retained).
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(YeF2 x y p buf bs pl rows n bo arr tx log builder cell pins Piece Mx Key Low eq_refl Hi Before Off Gu Pu Do)as(Loc&G1&Keep).
pose proof(YeDp x y p buf bs pl rows n bo arr tx log more records zones Piece Mx Key Low Hi Gu Ix Do)as I1.
pose proof Gu as(front&_&_&Ptr&_&_&_&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 DirX)in Ptr;injection Ptr as<-.
destruct(YeF4 x y p h directory more records zones buf bs pl rows n bo arr tx log Piece Mx Key Low Hi TxFit(Yuc(Yl x)x h directory more records zones(eq_sym(FrameId x))DirX)SnapX(proj1 Owned)(proj2 Owned)Do)as(DirY&SnapY&Retains).
split;[exact Loc|split;[exact(KeyI p x y Piece Mx Key Gu Do Ix0)|exists h,more]].
split;[exact Larger|split;[exact Grow|split;[exact G1|split;[exact I1|split]]]].
+exact(Ye6a x y tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Keep).
+split;[exact(Yuc y(Yl y)h directory more records zones(FrameId y)DirY)|split;[exact SnapY|split;[exact Owned|]]].
split;[intros a Own;exact(eq_trans(Keep a Own)(Previous a Own))|].
intros r Present;exact(Retains r(Retained r Present)).
- intros u z v At Key(Iu0&current&parts&Earlier&SoFar&Gu&Iu&Pu&DirU&SnapU&BufU&Previous&Retained)Do.
destruct(Source u At)as(item&finish&aw&i&addr&value&Addr&Row&Tab&Ord&Item).
destruct(YeCe item finish u bs pl rows n bo arr tx log builder aw i addr value Gu Row Tab Ord Item)as(Fit&Words).
destruct(Ye7K false index_body s u z addr buf v(proj1 Ms)At Addr Key Do)as(getter&mid&pre&last&got&Get&Entry&Arg&Read&A&After&Buf&Alloc&Exit&Cl&Time).
assert(Time0:lower<=clock mid)by(pose proof(YaO _ _ _ _ Get)as E;rewrite Run,Read in E;cbn[snd]in E;lia).
destruct(YeCa input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got D Root Get Nib NL Floor Before Off
ltac:(change(Ya1(Yl getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu)ltac:(change(Ywl(Yl getter)tx pins);rewrite Entry;exact Pu)Arg Fit
ltac:(change(Ywt(Yl getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words)U P Read Time0)as(New&Keep).
assert(Gp:Ya1 pre bs pl rows n bo arr tx log builder)by(change(Ya1(Yl pre)bs pl rows n bo arr tx log builder);rewrite After;exact New).
assert(Pp:Ywl pre tx pins).
{ change(Ywl(Yl pre)tx pins);rewrite After;change(Ywl mid tx pins).
apply(Ye6a getter mid tx cell pins);[change(Ywl(Yl getter)tx pins);rewrite Entry;exact Pu|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact Keep]. }
assert(Gg:Ya1 getter bs pl rows n bo arr tx log builder)by(change(Ya1(Yl getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu).
assert(Pg:Ywl getter tx pins)by(change(Ywl(Yl getter)tx pins);rewrite Entry;exact Pu).
assert(Q:Ywt getter bs pl rows n bo arr tx log builder addr 20)by(change(Ywt(Yl getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words).
destruct(YeFA input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got current directory parts records zones floor buf
D Root Get Nib NL Floor Before Off Gg Pg(Yuc(Yl u)getter current directory parts records zones ltac:(rewrite FrameId;exact Entry)DirU)
(YeDo u getter bs pl rows n bo arr tx log builder buf parts records zones Entry Iu)ltac:(change(YlB(Yl getter)current bs pl rows n bo arr tx log builder parts records zones);rewrite Entry;exact SnapU)FloorHeap NibHeap SpongeHeap Arg Fit Q U P Read Time0)as(h&more&Later&Growth&DirM&SnapM&IxM&ReadWrite).
assert(IndexAt:YqP pre bs pl rows n bo arr tx log builder buf more records zones)by(exact(YeDo mid pre bs pl rows n bo arr tx log builder buf more records zones After IxM)).
assert(Ip:YEh pre bs pl rows n bo arr tx log builder buf)by(exact(YeDl pre bs pl rows n bo arr tx log builder buf more records zones IndexAt)).
pose proof(Yn _ _ _ _ _ _ Root A)as ToAlloc.
assert(LowBs:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia).
assert(Site:Ye9r pre bs pl rows n bo arr tx log builder cell pins).
{ apply(Ye9u pre bs pl rows n bo arr tx log builder cell pins(YP _ _(proj1 M)_ _ ToAlloc)ltac:(change(w2n YG)with 2701132496 in Floor;lia)Before Off Gp Pp).
apply(YeA3 pre bs pl rows n bo arr tx log builder buf(path_mapped _ _ _ _ M ToAlloc)Buf ltac:(pose proof(w2n_lt tx);lia)Gp).
exact(YeA4 pre bs pl rows n bo arr tx log builder buf Ip). }
destruct(Ye9s start pre last bs pl rows n bo arr tx log builder buf cell pins v M(Yae _ _ _ D)ToAlloc Floor Before Low eq_refl Hi Buf Off Gp Pp Site Alloc)as(End&Frame).
pose proof Gu as(front&_&_&Ph&_&_&_&TxFit&_).
unfold Yo in Ph;rewrite(proj1 DirU)in Ph;injection Ph as<-.
assert(Protected:Ycx more records zones buf 64)by(exact(YXC current parts records zones more records zones buf 64 BufU ltac:(lia)Growth)).
destruct(YeDm start pre last h directory more records zones bs pl rows n bo arr tx log buf v
M(Yae _ _ _ D)ToAlloc LowBs Low Hi Align Buf Gp IndexAt(Yuc mid pre h directory more records zones After DirM)ltac:(change(YlB(Yl pre)h bs pl rows n bo arr tx log builder more records zones);rewrite After;exact SnapM)
(proj1 Protected)(proj2 Protected)Alloc)as(top&final&Larger&Extend&DirLast&Tables&Idx&AllocWrite).
assert(Kept:forall a,YE7 tx cell pins a ->memory z a=memory u a).
{ intros a Own;change(memory(Yl z)a=memory(Yl u)a);rewrite Exit,<-Entry;change(memory last a=memory getter a).
rewrite(Frame a Own);change(memory(Yl pre)a=memory getter a);rewrite After;exact(Keep a Own). }
assert(Im:I(Yl mid)).
{ apply(ReadI getter mid addr got Get Gg Arg Fit Q Read);now rewrite Entry. }
split;[rewrite Exit;apply(AllocI pre last v A Buf Gp Ip Alloc);now rewrite After|].
exists top,final;split;[lia|split].
+exact(YeBP hp h segments records zones more records zones final records zones ltac:(lia)
(YeBP hp current segments records zones parts records zones more records zones Earlier SoFar Growth)Extend).
+split;[change(Ya1(Yl z)bs pl rows n bo arr tx log builder);rewrite Exit;exact End|split].
*exact(YeDo last(Yl z)bs pl rows n bo arr tx log builder buf final records zones
ltac:(rewrite FrameId;exact Exit)Idx).
*split;[exact(Ye6a u z tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Kept)|split].
-- exact(Yuc last(Yl z)top directory final records zones ltac:(rewrite FrameId;exact Exit)DirLast).
-- split.
++change(YlB(Yl z)top bs pl rows n bo arr tx log builder final records zones);rewrite Exit;exact Tables.
++split.
**exact(YXC h more records zones final records zones buf 64 Protected ltac:(lia)Extend).
**split;[intros a Own;exact(eq_trans(Kept a Own)(Previous a Own))|].
intros r Present;apply(YeC4 last z bs pl rows n bo arr tx log builder Exit).
apply AllocWrite,(YeC4 mid pre bs pl rows n bo arr tx log builder After),ReadWrite.
exact(YeC4 u getter bs pl rows n bo arr tx log builder Entry r(Retained r Present)). }
destruct Result as(It0&top&more&Grow&Progress&Gt&It&Pt&DirT&Tables&Owned&Kept&Retains).
split;[exact It0|exists top,more];split;[exact Grow|split;[exact Progress|split;[exact Gt|split;[exact It|split;[|exact(conj Tables(conj Kept Retains))]]]]].
exact(Yuc(Yl t)t top directory more records zones(eq_sym(FrameId t))DirT).
Qed.
Theorem YeFC input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y10 pins ->Ya1 s bs pl rows n bo arr tx log builder ->Ywl s tx pins ->YqP s bs pl rows n bo arr tx log builder buf segments records zones ->YcM s hp directory segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeF3 s bs pl rows n bo arr tx log builder ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\
Ya1 t bs pl rows n bo arr tx log builder/\
YqP t bs pl rows n bo arr tx log builder buf more records zones/\
YcM t top directory more records zones/\
YlB t top bs pl rows n bo arr tx log builder more records zones/\
(forall a,YE7 tx cell pins a ->memory t a=memory s a) /\YLj s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut.
exact(proj2(YeFB input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor(fun _=>True)D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut I ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I))).
Qed.
Theorem YeFD input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->map fst pins=[24;32;48] ->Ya1 s bs pl rows n bo arr tx log builder ->Ywl s tx pins ->YqP s bs pl rows n bo arr tx log builder buf segments records zones ->YcM s hp directory segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeF3 s bs pl rows n bo arr tx log builder ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\
Ya1 t bs pl rows n bo arr tx log builder/\
YqP t bs pl rows n bo arr tx log builder buf more records zones/\
YcM t top directory more records zones/\
YlB t top bs pl rows n bo arr tx log builder more records zones/\
(forall a,YE7 tx cell pins a ->memory t a=memory s a) /\YLj s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off.
exact(YeFC input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor D Root KB Nib NL Floor Before Low Align Hi(Ye6d pins Off)).
Qed.
End Qaum.
Module Q1g.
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
Import Qav QZq QY9 Qxz QLz Qcy QX8 Q0T QTq QWW QWK QXn Qjg Qii QeE QdR QbN Qck Qjw QDP Qai Qag QvJ Qah Qa7 QgV Qaui QT7 QHq Qar.
Import alignment.
Import Qaum Qig Qdh Qfd Qep Qd8 Qhz QTx.
Theorem YeFE input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Ybm,en)=(None,fin) ->lower<=clock fin ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya1 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl u(w_ts w)pins ->YqP u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcM u hp directory segments records zones ->YlB u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\
Ya1 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YqP z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones/\
YcM z top directory more records zones/\
YlB z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones/\
(forall a,YE7(w_ts w)cell pins a ->memory z a=memory u a) /\
YLj u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)YbC=Some(ValWord buf)).
{ rewrite(YeCr body u _ Ce Full),<-(YeCr body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaH Ys1 Ybm=true)Hit));exact Nib. }
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(YeFD input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
exact(YeDN start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
-
pose proof(YaO _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End Q1g.
Module Qaun.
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
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QarU QJR Qma QdB QaE4.
Local Abbreviation item_body:=(Yi guestFn_htab_item).
Import Q4j QRX Qac Qcj.
Lemma YeFF {F}(x item finish:state 64 F)hp row ordinal addr value:YaB x hp row ->Yau row=20 ->Yl item=Yl x ->Ya item(strlit "t")(Yx row) ->Ya item(strlit "ordinal")ordinal ->evaluate(item_body,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->w2n addr+20<=dimword 64/\forall a,Ycz addr 20 a ->exists b len,YZ row b len/\YB b len a.
Proof.
intros R Width Entry T I Run.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yl item)=memaddrs(Yl x));now rewrite Entry).
pose proof(Ye6H x hp row R item Dom ltac:(intros b len a Seg Cell;change(memory(Yl item)a=memory(Yl x)a);now rewrite Entry))as Classified.
destruct(Ybkn item finish(Yx row)ordinal _ _ T I Classified Run)as[Bad|(key&v&Match&Fit&Words)];[discriminate Bad|].
injection Match as A V;subst key;rewrite Width in Fit,Words;exact(conj Fit Words).
Qed.
Lemma YeFG {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh row key:List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->List.In row fresh ->
(forall a,Ycz key 20 a ->exists b len,YZ row b len/\YB b len a) ->Ywt s bs pl rows n bo arr tx log builder key 20.
Proof.
intros B T G Member Cover h xs ys X Y All a Q.
destruct(Yp3 s hp h bs tx _ _ old fresh xs ys _ _ B T G X Y All)as(<- & <-).
destruct(Cover a Q)as(b&len&Seg&Cell);exists row,b,len;auto.
Qed.
End Qaun.
Module Qauo.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax.
Section Gate.
Context(gate mark:prog 64->bool) (allowed:funname->bool).
Fixpoint excludes_before_gate p:=if gate p then true else
negb(mark p) &&match p with|Seq x y|If _ x y=>excludes_before_gate x&&excludes_before_gate y|While _ x|Dec _ _ _ x=>excludes_before_gate x|DecCall _ _ f _ x=>allowed f&&excludes_before_gate x|Call(Some(_,Some(_,(_,x))))f _=>allowed f&&excludes_before_gate x|Call _ f _=>allowed f|_=>true
end.
Lemma YeFH p:excludes_site mark allowed p=true ->excludes_before_gate p=true.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[excludes_site excludes_before_gate];destruct(gate _)eqn:G;try reflexivity;intros Check;try exact Check;repeat match goal with|H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[? ?]end;repeat(apply andb_true_iff;split);try assumption;try(now apply IH).
match goal with k:option _|- _=>destruct k as[[dst[[tag[key body]]|]]|]end;try assumption;repeat match goal with|H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[? ?]end;repeat(apply andb_true_iff;split);try assumption;apply IH;assumption.
Qed.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma YeFI {F} p(s:state 64 F)q u:code s=Yh ->child_run p s q u ->gate p=false ->excludes_before_gate p=true ->excludes_before_gate q=true.
Proof.
intros C Step;destruct Step;cbn[excludes_before_gate];intros Before;rewrite Before;intros Q;try exact Q;apply andb_true_iff in Q as[_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply YeFH;eapply Yer;[exact closed|exact C|eassumption|].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply YeFH;eapply Yer;[exact closed|exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YeFJ {F} root(start:state 64 F)q u:code start=Yh ->excludes_before_gate root=true ->reached root start q u ->mark q=true ->exists p s,gate p=true/\reached root start p s/\reached p s q u.
Proof.
intros C Root Run M;assert(Path:excludes_before_gate q=true \/exists p s,gate p=true/\reached root start p s/\reached p s q u).
{ clear M;induction Run as[|p s x y Visit IH Edge];[left;exact Root|].
destruct IH as[Old|(pc&st&G&A&B)].
- destruct(gate p)eqn:G.
+right;exists p,s;repeat split;try assumption;exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge).
+left;exact(YeFI p s x y(YP _ _ C _ _ Visit)Edge G Old).
- right;exists pc,st;exact(conj G(conj A(reached_child _ _ _ _ _ _ B Edge))). }
destruct Path as[Check|Path];[|exact Path].
destruct(gate q)eqn:G.
- exists q,u;exact(conj G(conj Run(reached_root _ _))).
- destruct q;cbn[excludes_before_gate]in Check;rewrite G,M in Check;discriminate Check.
Qed.
End Gate.
End Qauo.
Module Qaup.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Local Abbreviation item_body:= (Yi guestFn_htab_item).
Import QaE2 QgV Qck QaE3.
Import extra.
Import list.
Import asm.
Import Qatu Qamy QaE4 QbB Qaa Qauo QGn QT7 QaT Qdu Qdm Qatw.
Definition YeFK(p:prog 64):=match p with|panLang.Call _ f(Var Local k::_)=>bool_decide(k=strlit "addr") &&existsb(fun g=>bool_decide(f=g))(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])
|_=>false
end.
Definition YeFL:=Eval vm_compute in call_closure 5000[] [strlit "htab_item"].
Definition YeFM f:=existsb(fun k=>bool_decide(k=f))YeFL.
Example account_scan_vector_gate:forallb(YaG YeFK YeFM)(functions guestAst)=true/\
excludes_before_gate YeCs YeFK YeFM Ydk=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YeFN:=Eval vm_compute in call_closure 5000[]
(map strlit["idx_start_account";"u256_eq";"memeq";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition YeFO f:=existsb(fun k=>bool_decide(k=f))YeFN.
Example account_scan_vector_addr:forallb(YaG YeFK YeFO)(functions guestAst)=true/\
local_path_check(strlit "addr")YeFO YeCx=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeFP {F}(initial x st:state 64 F)p:code initial=Yh ->reached QG.entry_call initial Ydk x ->reached Ydk x p st ->YeCs p=true ->p=YeCx.
Proof.
intros C Start Visit Mark;assert(A:invokes_name(strlit "idx_start_account")p=true).
{ destruct p;cbn[YeCs]in Mark;try discriminate Mark.
apply bool_decide_spec in Mark;subst;reflexivity. }
assert(In:List.In p(YUj(strlit "idx_start_account"))).
{ unfold YUj.
exact(Yc4(invokes_name(strlit "idx_start_account"))QG.entry_call initial st p C(Yn _ _ _ _ _ _ Start Visit)A). }
destruct account_index_caller_checked as(_&Only&_).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
Theorem YeFQ {F}(initial x st:state 64 F)p addr:code initial=Yh ->reached QG.entry_call initial Ydk x ->reached Ydk x p st ->YeFK p=true ->Ya st(strlit "addr")addr ->exists en finish aw i value,Ya x(strlit "aw")aw/\Ya en(strlit "t")aw/\Ya en(strlit "ordinal")i/\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
Yl en=Yl x.
Proof.
intros C Start Visit Mark Key;pose proof(YP _ _ C _ _ Start)as Cx.
destruct(YeFJ YeCs YeFK YeFM(proj1 account_scan_vector_gate)Ydk x p st
Cx(proj2 account_scan_vector_gate)Visit Mark)as(pc&ix&G&A&B).
pose proof(YeFP initial x ix pc C Start A G)as ->.
assert(K:Ya ix(strlit "addr")addr).
{ unfold Ya in*.
rewrite(YbkI YeFK YeFO(strlit "addr")YeCx ix(proj1 account_scan_vector_addr)(YP _ _ Cx _ _ A)(proj2 account_scan_vector_addr)p st B Mark)in Key;exact Key. }
destruct(YeDF Ydk initial x ix addr iteration_index_scope C Start A K)as(x' &en&finish&aw&i&value&Back&Aw&T&I&Item&Origin&_).
pose proof(YeDL x x' Cx Back)as ->;exists en,finish,aw,i,value;auto.
Qed.
End Qaup.
Module QOE.
Import Base.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw.
Import Ast.
Import Qew Qax.
Import string.
Import QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG.
Local Abbreviation item_body:= (Yi guestFn_htab_item).
Import QaE2 QgV Qck QaE3.
Import extra.
Import list.
Import asm.
Import Qatu Qamy QaE4 QbB Qaa Qauo QGn QT7 QaT Qdu Qdm Qatw Qaup Qaud Qaue.
Definition Ys0:list(funname*prog 64):=
[(strlit "add_balance_change",Yi guestFn_add_balance_change);
(strlit "add_nonce_change",Yi guestFn_add_nonce_change);
(strlit "add_code_change",Yi guestFn_add_code_change);
(strlit "bal_remove_change",Yi guestFn_bal_remove_change)].
Definition YeFR f body:=YeEo f body&&excludes_site(YhY(YeEn body)(fun _=>false))(fun _=>true)Ydk&&negb(YeEn body Ydk) &&forallb YeFK(YUj f).
Example scan_vector_origins:forallb(fun item=>YeFR(fst item)(snd item))Ys0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeFS f(vs:list(panSem.v 64))body ls rt arg:List.In(f,body)Ys0 ->lookup_code Yh f(arg::vs)=Some(body,(ls,rt)) ->FLOOKUP ls(strlit "addr")=Some arg.
Proof.
intros Choices Look.
unfold Ys0 in Choices;cbn[List.In]in Choices.
destruct Choices as[E|[E|[E|[E|[]]]]];inversion E;subst f body;clear E;unfold lookup_code in Look.
all:match goal with H:context[FLOOKUP Yh ?f] |- _=>let value:=eval vm_compute in(FLOOKUP Yh f)in
let Decl:=fresh in assert(Decl:FLOOKUP Yh f=value)by(vm_compute;reflexivity);rewrite Decl in Look end.
all:unfold lookup_code in Look;try(destruct(_&&_)%bool in Look;[|discriminate Look]);inversion Look;subst ls.
all:rewrite FLOOKUP_FUPDATE_LIST;destruct vs as[|a[|b[|c[|d rest]]]];reflexivity.
Qed.
Local Opaque guestAst Yh Ydk QG.entry_call.
Lemma YeFT {F}(caller:state 64 F)site f args body ls rt(vals:list(panSem.v 64))addr:YeFK site=true ->YN site f args ->List.In(f,body)Ys0 ->extra.OPT_MMAP(eval caller)args=Some vals ->lookup_code Yh f vals=Some(body,(ls,rt)) ->FLOOKUP ls(strlit "addr")=Some(ValWord addr) ->Ya caller(strlit "addr")addr.
Proof.
intros Sites Here Target A Look Key.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[<- <-];cbn[YeFK]in Sites;try discriminate Sites.
lazymatch type of A with|extra.OPT_MMAP _ ?es=_=>destruct es as[|first rest];[discriminate Sites|]end.
destruct first;cbn[YeFK]in Sites;try discriminate Sites.
match goal with kind:varkind|-_=>destruct kind;cbn in Sites;try discriminate Sites end.
apply andb_true_iff in Sites as[VarName _];apply bool_decide_spec in VarName;subst.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Binding in A;[|discriminate A].
destruct(extra.OPT_MMAP(eval caller)rest)as[tail|]in A;[|discriminate A];injection A as<-.
rewrite(YeFS _ _ _ _ _ _ Target Look)in Key;injection Key as ->;exact Binding.
Qed.
Theorem YeFU {F}(initial x u:state 64 F)f body addr:code initial=Yh ->reached QG.entry_call initial Ydk x ->List.In(f,body)Ys0 ->reached Ydk x body u ->Ya u(strlit "addr")addr ->exists en finish aw i value,Ya x(strlit "aw")aw/\Ya en(strlit "t")aw/\Ya en(strlit "ordinal")i/\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
Yl en=Yl x.
Proof.
intros C Start Target At Key.
pose proof scan_vector_origins as Checked;rewrite forallb_forall in Checked;specialize(Checked(f,body)Target).
cbn[fst snd]in Checked;unfold YeFR,YeEo in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as(((Origin&Scope) &Off) &Sites).
destruct Origin as((((D&Parents) &_) &_) &Head).
apply negb_true_iff in Off.
pose proof(YP _ _ C _ _ Start)as Cx.
destruct(Yf2(YeEn body)(fun _=>false)(fun g=>bool_decide(g=f))D Parents Ydk x u body Cx Scope Off At Head)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
rewrite(YP _ _ Cx _ _ Visit)in Look.
assert(Mark:invokes_name f site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
assert(In:List.In site(YUj f)).
{ unfold YUj;exact(Yc4(invokes_name f)QG.entry_call initial caller site C(Yn _ _ _ _ _ _ Start Visit)Mark). }
rewrite forallb_forall in Sites;specialize(Sites site In).
assert(W:Ya caller(strlit "addr")addr)by(exact(YeFT caller site f args body ls rt vals addr Sites Here Target A Look Key)).
exact(YeFQ initial x caller site addr C Start Visit Sites W).
Qed.
Import QY9 Qb1 QJR QY.
End QOE.
Module Q1h.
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
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QarU QJR Qma QdB QaE4.
Local Abbreviation item_body:=(Yi guestFn_htab_item).
Import Q4j QRX Qac Qcj Qaun QOE QgV.
Theorem YeFV {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder:code initial=Yh ->reached QG.entry_call initial Ydk x ->List.In(f,body)Ys0 ->reached Ydk x body u ->Ya u(strlit "addr")addr ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Ya1 x bs pl rows n bo arr tx log builder ->
(forall h before after r,List.Forall2(YaR x bs)(block_rows++[YaF])before ->List.Forall2(YaR x tx)tx_rows after ->YdQ x h(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(before++after) ->List.In r after ->Yj x tx 16=Word(Yx r) ->Yau r=20 ->exists hp old fresh,List.Forall2(YaR u bs)(block_rows++[YaF])old/\
List.Forall2(YaR u tx)tx_rows fresh/\
YdQ u hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) /\List.In r fresh) ->w2n addr+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder addr 20.
Proof.
intros C Start Target At Key Captured Group Retained.
destruct(YeFU initial x u f body addr C Start Target At Key)as(en&finish&aw&i&value&Aw&Table&Ordinal&Item&Origin).
destruct Group as(hp&old&fresh&Ptr&Align&High&BlockFit&TxFit&Bs&Ts&Bl&Tx&Unique&Groups&Bounds).
set(spec:=Build_record_table 16 20 24 32).
assert(Spec:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybn x tx tx_rows fresh spec Tx Spec)as(pre&r&post&Cut& ((_&Slot) &Size&_)).
change(Yj x tx 16=Word(Yx r))in Slot;change(Yau r=20)in Size.
assert(Name:aw=Yx r)by(pose proof(Captured aw Aw)as Eq;rewrite Slot in Eq;congruence).
assert(InFresh:List.In r fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact InFresh).
destruct(YeFF x en finish hp r i addr value(proj1(proj1 Groups r In))Size Origin
ltac:(now rewrite<-Name)Ordinal Item)as(Fit&Words).
destruct(Retained hp old fresh r Bl Tx Groups InFresh Slot Size)as(top&os&fs&B&Y&All&Member).
split;[exact Fit|exact(YeFG u top bs pl rows n bo arr tx log builder os fs r addr B Y All Member Words)].
Qed.
End Q1h.
Module Qez.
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
Definition YRK segments records zones bs tx buf cell:=Ycx segments records zones bs 80/\
Ycx segments records zones tx 72/\
Ycx segments records zones cell 8/\
Ycx segments records zones buf 64/\
Ycx segments records zones(YE bs)52.
Lemma YeFW hp segments records zones more rs zs bs tx buf cell:Ypc hp segments records zones more rs zs ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n cell+8<=w2n hp ->w2n buf+64<=w2n hp ->w2n(YE bs)+52<=w2n hp ->YRK segments records zones bs tx buf cell ->YRK more rs zs bs tx buf cell.
Proof.
intros Grow Bs Tx Cell Buf Code(B&T&C&S&K).
unfold YRK in*;repeat first[solve[eapply YXC;eassumption]|apply conj].
Qed.
Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,YcM s hp directory segments records zones/\
YlB s hp bs pl rows n bo arr tx log builder segments records zones/\
YqP s bs pl rows n bo arr tx log builder buf segments records zones/\
Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell.
Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yl t=Yl s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(Yuc s t hp directory segments records zones Frame Dir).
- split.
+change(YlB(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(YeDo s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qez.
Module Qj7.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QwL QdW Qdh QzZ QcC Qgh Qdi QfU QdO Qiv QaH Qae Qaq QsX QZ QY QU Qfp Qzn.
Open Scope N_scope.
Lemma YeFX {F}(s:state 64 F)hp tab segments records:Ynv s hp tab 20 24 segments(fun _ p=>records p) ->exists keys nodes order pos cap,YdI s tab keys nodes order pos 20 24 cap/\
w2n order+(cap+1)*8<=w2n hp/\2<=cap/\
Yj s tab 80=Word(n2w cap) /\YvO segments tab 24 keys nodes order cap.
Proof.
intros[Empty|(Full&Rows)].
- destruct Empty as(ks&ns&ord&half&Layout&Head&_&Min&_&_&_&End&Sep).
exists ks,ns,ord,(n2w 0),(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
- destruct Full as(ks&ns&ord&half&pos&next&Sep& ((Layout&Head) &_) &_&_&Min&_&_&_&End).
exists ks,ns,ord,pos,(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
Qed.
Theorem YvX {F}(s t:state 64 F)hp top tab segments more records zones:YcM s hp tab segments records zones ->
(forall b len,Yen s hp tab segments records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->forall b len,Yen t top tab more records zones b len ->Yen s hp tab segments records zones b len.
Proof.
intros Dir Keep b len[Table|[Record|(ad&kind&R&Slot& ->)]];[left|right;now left|right;right].
- pose proof Dir as(_&_&_&_&Index&_).
destruct(YeFX s hp tab segments records Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
assert(HeadPiece:Yen s hp tab segments records zones tab 88).
{ left;exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yj t tab off=Yj s tab off).
{ intros off Off;unfold Yj;apply(Keep tab 88 HeadPiece);unfold YB.
pose proof(Ynk s hp tab segments records zones Dir tab 88 HeadPiece)as(_&_&Fit).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' &ns' &ord' &pos' &cap' &Layout' &End' &_&Cap' &_&Piece).
pose proof Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Layout' as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite(Header 32)in Keys' by lia.
rewrite(Header 40)in Nodes' by lia.
rewrite(Header 48)in Order' by lia.
rewrite(Header 80)in Cap' by lia.
rewrite Keys in Keys';injection Keys' as<-.
rewrite Nodes in Nodes';injection Nodes' as<-.
rewrite Order in Order';injection Order' as<-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
- exists ad,kind;split;[exact R|split;[|reflexivity]].
assert(Piece:Yen s hp tab segments records zones ad 40)by(right;left;auto).
unfold Yj in*;rewrite<-(Keep ad 40 Piece(ad+n2w(Yv8 kind))%w).
+exact Slot.
+assert(Off:Yv8 kind<=32)by(destruct kind;cbn;lia).
pose proof(Ynk s hp tab segments records zones Dir ad 40 Piece)as(_&_&Fit).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qj7.
Module Qm0.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qj7 QdW Qdh Qas Qaq Qa3 QbP Qb9 Qcj.
Open Scope N_scope.
Definition Y46 {F}(s:state 64 F)hp directory segments records zones ceiling:=
(forall b len,Yen s hp directory segments records zones b len ->w2n b+len<=ceiling) /\
(forall item,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx item)) ->YaB s hp item ->forall b len,YZ item b len ->w2n b+len<=ceiling).
Lemma YeFY {F}(s:state 64 F)hp directory segments records zones ceiling:YcM s hp directory segments records zones ->w2n hp<=ceiling ->Y46 s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split.
- intros b len Piece;pose proof(Ynk s hp directory segments records zones Dir b len Piece)as(_&_&End);lia.
- intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(Yhi _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.
Lemma YeFZ {F}(s t:state 64 F)hp top directory segments more records zones ceiling index:YcM s hp directory segments records zones ->Y46 s hp directory segments records zones ceiling ->
(forall b len,Yen s hp directory segments records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaB s hp index ->YaB t top index ->Y46 t top directory more records zones ceiling.
Proof.
intros Dir(Directory&Index)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YvX s t hp top directory segments more records zones Dir Keep b len Piece).
- intros item Name Ready b len Piece.
assert(At:Yx item=Yx index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Ya8 t top top item index(YaQ t top item Ready)(YaQ t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
End Qm0.
Module QtD.
Import Base Classical.
Import words.
Import panSem.
Import Qm0 Qez Qfd Qd8 Qdh Qig Qar Qae Qac QkB QXQ.
Open Scope N_scope.
Definition Ygd {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,YcM s hp directory segments records zones/\
YlB s hp bs pl rows n bo arr tx log builder segments records zones/\
YqP s bs pl rows n bo arr tx log builder buf segments records zones/\
Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell/\
Y46 s hp directory segments records zones ceiling.
Lemma YRJ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma YeFa {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yo s hp ->w2n hp<=ceiling ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions(YeFY s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma YAk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Yl t=Yl s ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(Yuc s t hp directory segments records zones Same Dir).
- split.
+change(YlB(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(YeDo s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Y46(Yl t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End QtD.
Module Qys.
Import Base Classical.
Import words.
Import panSem.
Import Qm0 Qez Qfd Qd8 Qdh Qig Qar Qae Qac QkB QXQ.
Open Scope N_scope.
Import finite_map.
Import QbP Qk4 QkS QtD Qig Qfd QaI QaR Qc0 QaW Qa9 QaQ Qas QbA Qae Qad Qcm Qbs Qaq QacU Qbd QY.
Definition YFd {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Prop:=let builder:=BuilderKeyBuffer buf in
let regular:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,Yo s hp/\YcM s hp directory segments records zones/\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\
Yc1 s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)) ->YaB s hp r) /\
(forall r,List.In r(old++fresh) ->Yud segments records zones r) /\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\
Yau index=28/\w2n arr+128<=w2n(Yx index) /\YaB s hp index/\
Yaw(YMr bs tx(old++fresh))index/\Yaw(fun b len=>b=buf/\len=64)index/\
Yud segments records zones index/\Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell/\Y46 s hp directory segments records zones ceiling.
Theorem YeFb {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YFd s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp&segments&records&zones&Dir& (old&fresh&B&T&Group&Sep) &Ix&Floor&Bound&Regions&Reads).
pose proof Dir as(Ptr&_).
destruct(Ix hp old fresh Ptr B T Group)as(index&Name&Width&Order&Ready&Apart&Scratch&SepIndex).
exists hp,segments,records,zones,old,fresh,index.
split;[exact Ptr|split;[exact Dir|split;[exact B|split;[exact T|split;[exact(Y4k s hp _ _ Group)|]]]]].
split;[intros r In _;exact(proj1(proj1 Group r In))|].
exact(conj Sep(conj Name(conj Width(conj Order(conj Ready(conj Apart(conj Scratch(conj SepIndex(conj Floor(conj Bound(conj Regions Reads))))))))))).
Qed.
End Qys.
Module Qn0.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Lemma Yhx {F}(s:state 64 F)hp top base specs xs ys:List.Forall2(YaR s base)specs xs ->List.Forall2(YaR s base)specs ys ->
(forall r,List.In r xs ->Ybd s hp r) ->(forall r,List.In r ys ->Ybd s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaR s base spec ?peer|-_=>assert(E:r=peer)by(apply(Ya8 s hp top r peer(Rx r(or_introl eq_refl))
(Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem YeFc {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n msg+176<=w2n packet ->owns packet bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span After Own BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YB in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b n Own Seg)as Ext;unfold YV in Ext;destruct Ext;[right|left];lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qn0.
Module QC7.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7.
Definition Yyy {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes:Prop:=let builder:=BuilderKeyBuffer buf in
let regular:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,Yo s hp/\YcM s hp directory segments records zones/\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\
Yc1 s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)) ->YaB s hp r) /\
(forall r,List.In r(old++fresh) ->Yud segments records zones r) /\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\
Yau index=28/\w2n arr+128<=w2n(Yx index) /\YaB s hp index/\
Yaw(YMr bs tx(old++fresh))index/\Yaw(fun b len=>b=buf/\len=64)index/\
Yud segments records zones index/\Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell/\(forall b len,Yen s hp directory segments records zones b len ->YV b len packet bytes) /\
(forall b len,YZ index b len ->YV b len packet bytes).
Theorem YeFd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:mapped s ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yyy t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway)Ptr Stop Grow Tables Own Packet Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
destruct Tables as(hh&os&fs&ws&Hh&Al&Max&Before&TxEnd&Fence&Msg&FF&_&_&Bo&Tx&Warm&Gr&ND&Bounds).
change(Yo s hh)in Hh;unfold Yo in Hh;rewrite Ptr in Hh;injection Hh as<-.
assert(Full:forall r,List.In r(os++fs) ->Ybd s hp r/\Yaw owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(Yhx s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(Ycw s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yu2 s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Ynk s hp dir parts records zones Dir b len Piece)as(_&_&End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(IndexAway b len Seg)as Far;destruct(Yde s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkI s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YvX s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
Theorem YeFe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:mapped s ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YFd t bs pl rows n bo arr tx log buf cell dir floor(w2n top).
Proof.
intros M C H T Grow Tables Owned After Names Index Dom Byte Write.
destruct(YeFd s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes
M C H T Grow Tables Owned After Names Index Dom Byte Write)as(h&parts&records&zones&old&fresh&index&Ptr&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Gap).
unfold Yo in Ptr,T;rewrite T in Ptr;injection Ptr as<-.
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeFY t top dir parts records zones(w2n top)Dir(N.le_refl _)).
Qed.
Lemma YeFf {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling packet bytes:YFd s bs pl rows n bo arr tx log buf cell dir floor ceiling ->ceiling<=w2n packet ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h&parts&records&zones&old&fresh&index&H&D&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)L.
exists h,parts,records,zones,old,fresh,index.
do 17(split;[assumption|]).
split;intros b len Piece;left;[pose proof(proj1 Reads b len Piece)|pose proof(proj2 Reads index Name Ready b len Piece)];lia.
Qed.
End QC7.
Module Qauq.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH.
Open Scope N_scope.
Lemma YeFg {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->Y2z s t ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->Ya1 t bs pl rows n bo arr tx log builder.
Proof.
intros bs tx log(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State H Ht Al Span Gl D B W;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YJ(or_intror(conj eq_refl eq_refl))).
exists next,old,fresh;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite(Gl(strlit "bs")ltac:(cbn;auto 8));exact Bs|split;[rewrite(Gl(strlit "ts")ltac:(cbn;auto 8));exact Ts|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]|exact Block].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(YczK s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart;apply(W x Earlier).
apply(Apart log YJ);left;unfold Ybq;right;right;right;left;right;auto.
Qed.
End Qauq.
Module Qaur.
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
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qqq QAc.
Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family Ygj)YwN=true.
Proof. vm_compute;reflexivity. Qed.
Import Qauq Qb1.
Theorem YeFh {F}(start s t:state 64 F)bo arr idx w pl rows n builder:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->evaluate(Ygj,s)=(None,t) ->Ya1 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M Base Site St Group Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:Ygg s).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ygj,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbVk(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YeFg s t pl rows n bo arr idx w builder hp next Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yar _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(YcaX s t hp Ms Hp Hi Run);lia.
Qed.
End Qaur.
Module Qtx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez Qb1 Qar QsG Qjs QdW QauC Qhz QgN Qbq Qcm Qbs QbA Qas Qaq Qa3 Qd8 Qdh QbP Qig QQ QG QN QT QJ Qaf Qab Qaa Qae Qad Qem QU Qm0 QtD.
Open Scope N_scope.
Theorem YeFi {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya1 t bs pl rows n bo arr tx log builder/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yo in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yo in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:Ydo(Ybq bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,Yen s hp directory parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Ynk s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yd4u s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(Yps s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeDk s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap(Y26 _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(Yhi _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(YeF8 s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
apply(YeFZ s t hp top directory parts parts records zones ceiling index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yhi _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
Qed.
Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya1 t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(YeFa s hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(YeFi s t hp top bs pl rows n bo arr tx log buf cell directory floor(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated&Bound).
exact(conj Updated(YRJ t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import QAc Qbm QfX Qcs Qao QdA Qqq Qaur QD1 Qac Qan Qag Qbo.
Example empty_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family Ygj)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n hp ->evaluate(Ygj,s)=(None,t) ->exists top,table_heap_frame s t hp top/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:Ygg s).
{ exists hp;split;[exact Ptr|unfold YtC;change(w2n hp<=scratchStart)in Limit;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)B(Yvw start M B)
(Ygj,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&P&_&_&Align).
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_empty")_ Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look.
destruct(YbVk(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms
ltac:(exists hp;split;[exact Ptr|lia])Body)as(other&Q&Size&Upper).
assert(Q':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Q).
unfold Yo in Q',P;rewrite Q' in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C&Key).
exact(Yar _ _ C(Ygj,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(YcaX s t hp Ms Ptr Limit Run);lia.
Qed.
Theorem YeFj {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n YG<=w2n bs ->evaluate(Ygj,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)as(top& [Old New Align Span _ _ Domain Byte Keep] &Names).
exact(active_catalog_older_frame s t hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)Names).
Qed.
End Qtx.
Module QYi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qez Qb1 Qar Qtx QbP QA9 QFn QiT QiV Qau Qad QWv QPP QQw Qbf QyG QQ QG QN QT QJ Qaf Qab Qaa Qac Qae QZ QU Qaw QY Qbr QaK QaN QuT QrL Qabq QtD Qfn Qe8 QgN Qbo QaX QmT QC0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Example wrapper_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k YdNo)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QYi.
Module Qaus.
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
Lemma YeFk {F}(s t:state 64 F)packet msg:code s=Yh ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->eval s YLm=Some(ValWord(n2w 0)) ->evaluate(YdG,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post,reached YdG s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Yl en=Yl s/\Ya en(strlit "msg")msg/\reached YdG s YkN post/\Yl post=Yl mid/\
Ya post(strlit "out")packet/\evaluate(YkN,post)=(Some(panSem.Return(ValWord packet)),t).
Proof.
intros C Out Msg Guard E;rewrite(proj2 Yq1)in E.
set(sel:=If YLm create_branch YJM).
assert(Route:evaluate(sel,s)=evaluate(YJM,s)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel YkN,s)=(Some(panSem.Return(ValWord packet)),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
destruct(evaluate(YJM,s))as[[r|]post]eqn:Call.
{ injection E as -> ->;exfalso;exact(Yiq YJM eq_refl _ _ _ Call). }
rename E into Results.
destruct(Yrh _ _ _ _ _ Call)as(vs&p&ls&rt&value&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yh(strlit "process_message")=Some([(strlit "msg",One)],(Ycj,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
set(post:=set_var(strlit "frame")value(set_locals(locals s)mid))in*.
destruct(YbCt post t _ Results)as(out&frame&Word&Fr).
assert(Ret:value=ValWord frame).
{ unfold post,Ya in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;now injection Fr. }
subst value.
assert(Tick:clock s<>0)by exact(YET _ _ _ _ _ Call).
assert(Left:reached YdG s sel s)by(unfold sel;rewrite(proj2 Yq1);eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Enter:reached YdG s Ycj en).
{ eapply reached_child;[eapply reached_child;[exact Left|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycj ls rt);exists vs;auto. }
assert(At:reached YdG s YkN post).
{ rewrite(proj2 Yq1);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel YkN s post Route). }
assert(Bind:Ya post(strlit "out")packet).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(Message:Ya en(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Msg;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _;unfold en;rewrite<-LocalShape;reflexivity. }
exists en,mid,frame,post;exact(conj Enter(conj Exec(conj eq_refl(conj Message(conj At(conj eq_refl(conj Bind Results))))))).
Qed.
Theorem YeFl {F}(s t:state 64 F)msg ptr packet:code s=Yh ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached Ybf s YkN post/\Yl post=Yl mid/\
Ya post(strlit "out")packet/\evaluate(YkN,post)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\
table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(YgK _ _ _ _(proj1 Yq1)_ _ _ _ _(reached_root Ybf s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y41 _ _ _ _ _ Path)as Steps;change(follows_route YoK Yho s YdG route)in Steps.
destruct(YPY s route YdG msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQD(strlit "out")YdG ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeFk route last packet msg(YP _ _ C _ _ Visit)Out Arg(Yd0Z route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(YjU _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YAW s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YK8 s route YdG packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
pose proof(Yn _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yo en stop)by(change(Yo(Yl en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(Yz9 key(Reflected key In)s route YdG packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbD _ _ _ _ Full).
- exact(QQw.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yl en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(Yn _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qaus.
Module Qaut.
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
Import QgN Qc0 Qbh QaI Qard Qcp QjS Qare Qart Qars Qarr Q2M QiQ Qaru QuY QLz Qarw Qarx Qxz QbP Qarz QeE Qas0 Qjw Qew Qck QdR QaV QfZ Qou Qas1 Qas2 Qc6 Qgg QeQ Qoy Qc1 QlG Qeu Qc9 Qas3 Qfl QfE QbL QarO QarP QarS Qas4 Qas5 Qas6 Qas7 Qas9 Q6b Qwa QaP QasA QFC QgM QmJ Qtl QaG QaO QaL QcX Qah.
Lemma YeFm {F} copies tail(s t:state 64 F)out a ret:Ya s(strlit "out")out ->(forall d src,List.In(d,src)copies ->a<>(out+n2w d)%w) ->evaluate(copy_fields copies tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\code u=code s/\Ya u(strlit "out")out/\memory u a=memory s a.
Proof.
revert s;induction copies as[|[d src]tl IH];intros s O Away Run.
- exists s;auto.
- destruct(YcO _ _ _ _ _ _ Run)as(v&Write&Next).
destruct(YtR _ _ _ _ Write)as(x&Read);destruct(Yg4 s _ x Read)as(w& ->).
destruct(YbK _ _ _ _ _ _(Ybe s _ out(n2w d)O)Read Write)as(_&_&Keep).
pose proof(proj1(Ybl _ _ _ _ Write))as Loc.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Loc;exact O).
destruct(IH v Ov(fun d src I=>Away d src(or_intror I))Next)as(u&E&C&U&Mem).
exists u;split;[exact E|split;[rewrite C;exact(evaluate_code_invariant _ _ _ _ Write)|split;[exact U|rewrite Mem;exact(Keep a(Away d src(or_introl eq_refl)))]]].
Qed.
Theorem YeFn {F}(s t:state 64 F)out a ret:code s=Yh ->Ya s(strlit "out")out ->
(forall i,i<96 ->a<>(out+n2w i)%w) ->evaluate(YkN,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C O Away Run;rewrite(proj1 result_shape)in Run.
assert(Safe:forall d src,List.In(d,src)YbCo ->a<>(out+n2w d)%w).
{ intros d src I;apply Away;cbn[YbCo List.In]in I;repeat destruct I as[I|I];try contradiction;injection I as<- <-;lia. }
destruct(YeFm YbCo YbCp s t out a ret O Safe Run)as(x&E&Cx&Out&Kept).
rewrite(proj1(proj2 result_shape))in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&value&mid&u&_&Look&Body&Tail& ->).
assert(D:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
assert(Code:code x=Yh)by congruence.
pose proof(Yaj _ _ _ _ _ _ _ _ _ Code D Look)as ->.
assert(M:memory mid=memory x).
{ exact(f_equal fst(@Yf7 F(fun _=>false)ltac:(intros f H;discriminate H) (Yi guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock x))mid _ Code Body)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Oe:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sep:forall i,List.In i[72;16;24;8;80;88] ->a<>(out+n2w i)%w).
{ intros i I;apply Away;repeat destruct I as[<-|I];try contradiction;lia. }
destruct(YbCn _ _ _(proj2(proj2 result_shape))entry u _ out _ Oe Sep(or_intror(ex_intro _ ret eq_refl))Tail)as(_&W).
change(memory u a=memory s a);rewrite W;change(memory mid a=memory s a);now rewrite M.
Qed.
End Qaut.
Module Qauu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QtD Qm0 Qez Qjs QdW Qdh Qfd Qig Qd8 QbP QacU QTx Qcj Qc0 QaA Qb1 Qar Qas Qdc Qa3 Qaq Qae Qbq Qcm Qbs QaW Qa9 Qbd QaQ QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Theorem YeFo {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns(packet protected:word64) (size bytes:N):
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Ptr Top Domain Byte DirectoryName IndexName Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct Tables as(h&os&fs&ws&Hw&_&_&BsEnd&TxEnd&LowMsg&HighMsg&FirstEnd&_&_&B&X&_&All&_).
unfold Yo in Hw;rewrite Ptr in Hw;injection Hw as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Full:YdQ s hp owns(os++fs)).
{ apply(YczJ s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(Yp3 s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r b len a Mem Seg(Lo&End).
destruct(proj1 Full r Mem)as((FloorT&Width&Stride&Contents) &Apart).
pose proof(Yhi _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_&_&Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:YnI s t bs 80).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:YnI s t tx 72).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
destruct(YeC2 s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh
Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,Yen s hp directory parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a(L&H);pose proof(proj1 Reads b len D).
apply Keep;[lia|left;lia]. }
destruct(Ix hp old fresh Ptr Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexReady:YaB t hp item).
{ pose proof Ready as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(YfL s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2 Reads item Index Ready b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(Yps s t hp hp directory parts parts records zones Dir M Domain Byte Top(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros top post fresh' H' B' T' G';unfold Yo in H';unfold Yo in Top.
rewrite Top in H';injection H' as<-.
destruct(Yp3 t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(YeFZ s t hp hp directory parts parts records zones(w2n fence)item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
Theorem YeFp {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&Low&High&_).
exact(YeFo s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index
ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End Qauu.
Module QQM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgx Qeg ProtectedGlobal Qag Qa2 Qf5 Qd2 QbD Qap QZ Qbo Qae Qad QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YeFq {F}(s t:state 64 F)child rec ret hp keys:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)keys=true ->
(forall k,List.In k YdAE ->List.In k keys) ->mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjR s child ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->table_heap_frame s t hp hp/\
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Check Cover M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run.
destruct(YdAG s t child rec ret keys Check M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:forall k,List.In k YdAE ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(Keys k(Cover k I))).
split;[constructor|exact Keys].
- exact Ptr.
- unfold Yo;rewrite Names by(cbn;tauto);exact Ptr.
- exact Align.
- exact(conj(N.le_refl _)High).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- exact Dom.
- exact Byte.
- intros a Bound;apply Keep;destruct Fr as(_&Limit&_);change(w2n child+280<=2965299200)in Limit.
change(w2n Yz)with scratchStart in High;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QQM.
Module Qauv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbo QAI Qc0 QaA QacU Qtx Qb1 Qar QbP QtD QQ.
Open Scope N_scope.
Theorem YeFr {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YHE s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(YeFi s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YeFs {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(YeFr s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first(w2n fence)owns).
Qed.
End Qauv.
Module QFP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qgx QQM Qeg Qauv Qc0 QtD QaA Qb1 Qar QbP QacU Qbo Qae Qap QbD QQ QN QT Qaf QJ ProtectedGlobal Qag Qa2 Qf5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yrf:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example handler_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)Yrf=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeFt {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjR s child ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeFq s t child rec ret hp Yrf handler_catalog_keys
ltac:(intros k I;cbn[YdAE Yrf List.In List.map]in*;tauto)M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame&Keys).
apply(YeFs s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QFP.
Module Qauw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaut QmJ Qaap Qauu Qaq Qc0 QaA QtD Qar QFP ProtectedGlobal Qag Qa2 Qae Qad QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yh.
Example result_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)YkN)Yrf=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeFu {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YkN,s)=(Some(panSem.Return rv),t) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k 5)YkN(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeFn s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Yd5O s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp
packet 96 protected bytes Tables Ptr Top Align(conj(N.le_refl _)High)_ _ Domain Byte Owned Low End _ _ _ _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+unfold YV;right;lia.
+unfold YV;right;lia.
+unfold YV;right;lia.
+intros a _;exact(Keep a).
- refine(YeFo s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ Owned ltac:(lia)Low End Keep).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
Qed.
End Qauw.
Module QDa.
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
Import Qar Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT Qats Qjs QdW QkB Qdh Qhz Qq7 Qzn QA6 QeE Qag QBD Qoh QkS QZE Qfd Qau6 Qez QauE Qig Qm0 QtD Qep Qd8 Qcj Qaz.
Theorem YeFv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:let builder:=BuilderKeyBuffer buf in
let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s h owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yaw external item) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(forall b len a,external b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeDZ s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(Yp3 s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(YeDq s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' &h&dest&index&OldHp&NewHp&Name&Same&Old&New).
unfold Yo in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YeBl hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeFW hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(YeFZ s t hp top directory parts more records zones ceiling index
Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.
Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s h owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yaw external item) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
(forall b len a,external b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_).
pose proof(YeFa s h bs pl rows n bo arr tx log buf cell directory floor(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(YeFv s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated&Keep).
exact(conj(YRJ t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem YeFw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret:let builder:=BuilderKeyBuffer buf in
let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s h owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaR s bs)(block_rows++[YaF])os ->List.Forall2(YaR s tx)tx_rows fs ->YdQ s h owns(os++fs) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/False \/exists q,List.In q(os++fs) /\Yx q<>tab/\YZ q b len) /\YB b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End QDa.
Module Qaux.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QDa Qb1 Qez QtD QaA Qc0 QgH QacU Qas Qdc Qcj Qbq Qcm Qbs QaW Qa9 Qbd QaQ Qar Qaz QY QU QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YeFx {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in
let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaF]else tx_rows) ->Yj s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdQ s hp owns(old++fresh))by(eapply YczJ;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])os ->List.Forall2(YaR s tx)tx_rows fs ->YdQ s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yaw owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Yp3 s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaT t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd51 s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd51 s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(YeFv s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
End Qaux.
Module QFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Definition query_owned(addr:word 64):=w2n addr+20<=dimword 64/\forall a,Ycz addr 20 a ->exists b len,owns b len/\YB b len a.
Definition Ys5 ceiling(s:state 64 F):=YaT s bs tx msg fence first owns/\
Ygd s bs pl rows count bo arr tx log buf cell directory floor ceiling.
Lemma YEm ceiling(s t:state 64 F):Yl t=Yl s ->Ys5 ceiling s ->Ys5 ceiling t.
Proof.
intros Frame(Tables&C);split.
- change(YaT(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YAk s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.
Theorem YeFy ceiling(s t:state 64 F)addr:mapped s ->Ys5 ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->Ys5 ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybn s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YEm ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YeFx ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yx item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YEm ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem YeFz ceiling(s t:state 64 F)addr ret:mapped s ->Ys5 ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ys5 ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YEm ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YeFx ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaF(Yx item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YEm ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End QFo.
Module Qauy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qauw Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QacU QaA Qtx QtD QFo QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Theorem YeG0 {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\
YaT en bs tx msg fence first(Yah owns packet stop) /\
Ygd en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaT mid bs tx msg fence first(Yah owns packet stop) ->Ygd mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT t bs tx msg fence first(Yah owns packet stop) /\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeFl s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeFi s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a)Keys))as Retained.
pose proof(Yd01 s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaT post bs tx msg fence first(Yah owns packet stop)).
{ change(YaT(Yl post)bs tx msg fence first(Yah owns packet stop));rewrite Post;exact Mt. }
pose proof(YAk mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(YeFu post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaT(Yl t)bs tx msg fence first(Yah owns packet stop));rewrite Final;exact Lt.
- exact(YAk last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qauy.
Module QL7.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qar Qbs Qcm QjR QdQ Qa3 QcK.
Import alignment.
Import QGa QIZ Qb1 Qev QeS Qaq Qdu Qib Qcj Qasu Qk4 QnF Qbg QbP QHq Qdh Qfd Qig QkS QauC QmQ Qez Qep Qd8 Qhz Qq7 Qoh QBD Qatp.
Theorem YeG1 {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YHA s bs pl rows n bo arr ->YcM s hp0 directory parts records zones ->Y2R s hp0 bs parts records zones ->Ywb directory records zones floor ->floor<=w2n hp0 ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->Ycx parts records zones bs 80 ->Ycx parts records zones cell 8 ->Ycx parts records zones keybuf 64 ->Ycx parts records zones(YE bs)52 ->exists tx log,Yo s tx/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf/\w2n arr+128<=w2n keybuf/\w2n keybuf+64<=w2n tx/\
Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp&log&buf&old&r&H&J&Buf&Align&Arr&Fit&Bl&Gr&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Dir LayoutFloor HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as<-.
destruct(YtW start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T&Bg&Dom&Byte&Cells).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YNM start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YcnF t hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(YczW s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(YczQ s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.
destruct(YeBi start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)as(last&_&_&_&FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yo in Last,Q;rewrite Q in Last;injection Last as<-.
set(more:=Ypn parts hp stop).
assert(Progress:Ypc hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->Ycx more records zones b len).
{ intros b len Min Max;pose proof Dir as(_&_&_&Bound&_&Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p&cap&P&L&R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:Ya1 t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(YczM s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
exists stop,more,records,zones;split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+exact(YeDj s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+intros b len Seg.
destruct(YcnH t stop fresh _ q Layout New)as(hq&Start&_&Rq).
pose proof(YtY t hq q Rq b len Seg)as Low.
pose proof(Yde t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_&End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(YXC hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(YXC hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(YXC hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(YXC hp parts records zones more records zones(YE bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yo in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(YuK t stop stop bs _ old xs B Bx _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(YuK t stop stop hp _ fresh ys Slots Ty _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+rewrite(Yar _ _(proj1 fresh_keeps_index_global) (_,s)(YP _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+split;[exact Width|split;[exact Order|split]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfL s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(Yhi s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YB in Cell;apply Cells;lia.
*split.
2:{ exact(conj Scratch(YeDj s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(YcnH t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Yde t hq q b len Rq Sq);pose proof(Yde s hp r c k Ready Seg);right;lia.
Qed.
End QL7.
Module QnD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qca QL7 Qez Qc2 Qb1 Qar Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaV QbJ Qae QaB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YRF(system:bool):prog 64:=if system then Yi guestFn_process_unchecked_system_transaction else Yai.
Definition Ydg(system:bool):prog 64:=match YRF system with Seq _ tail=>tail|_=>Skip end.
Example checked_transaction_fresh_prefix system:YRF system=Seq Qc2.fresh_tx_call(Ydg system).
Proof. destruct system;reflexivity. Qed.
Theorem YeG2 {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YRF system)s ->evaluate(YRF system,s)=(Some(panSem.Return rv),t) ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(YRF system)s(Ydg system)mid/\
evaluate(Qc2.fresh_tx_call,s)=(None,mid) /\
evaluate(Ydg system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid/\
YbR mid bo arr pl rows n bs cell/\
w2n arr+128<=floor/\
w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\
Ya1 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaD Qc2.fresh_tx_call(Ydg system)s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Site:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YeCV start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeG1 start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf)))))))))).
Qed.
Theorem YeG3 {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YRF system)s ->evaluate(YRF system,s)=(Some(panSem.Return rv),t) ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,reached(YRF system)s(Ydg system)mid/\
evaluate(Qc2.fresh_tx_call,s)=(None,mid) /\
evaluate(Ydg system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid/\
YbR mid bo arr pl rows n bs cell/\
w2n arr+128<=floor/\
w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\
Ya1 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
destruct(YeG2 start s t system lower bo arr pl rows n bs cell rv M B U P Cut At Run C CellOrder)as(w_mid&w_tx&w_log&w_keybuf&w_directory&w_floor&_&Result).
exists w_mid,w_tx,w_log,w_keybuf,w_directory,w_floor;exact Result.
Qed.
End QnD.
Module QFd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez QDa QAD Qeb Qb1 QiS QaW Qbd QaQ Qbs Qar Qaz Qa9 Qac Qay QQ QG QN QT QJ Qaf QY Qas Qbq Qcm QaH QU Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Y64(block:bool):prog 64:=YEf(if block then BlockRead else TransactionRead)(Var Local(strlit "addr"))(Const(n2w 1)).
Theorem YeG4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y64 block,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
(forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaF else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaF]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yx r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybn s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybn s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YEg kind)=Some(ValWord(Yx r))).
{ destruct block;cbn[kind base row]in*.
- exact(YB7 s "bs" bs 72(Yx r)Bs Slot).
- exact(YB7 s "ts" tx 8(Yx r)Ts Slot). }
change(evaluate(YEf kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YEg kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yi guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yx r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycz addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a In;rewrite Width in In.
refine(Yxw bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yx r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yd0S en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(YeFw en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.
Theorem YeG5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y64 block,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(YeG4 s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables&Final&Keep).
split;[exact Tables|split;[exact Final|]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybq;right;right;right;right;right;split;reflexivity.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QFd.
Module QCi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFd Qez QsO QsG Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz QAD Qeb QDk QiQ Qcy QaV Qac Qbm QgG QaZ QuU QbT Qaj Qan Qcz QCn Qog Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya1 s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Lemma YHl {F}(s t:state 64 F):Yl t=Yl s ->active_catalog s ->active_catalog t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya1(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=YHl.
Theorem YeG6 {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y64 block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeG5 x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaD(YdZ 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmT opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4s _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Ypq _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaD(Y64 true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(YjL _ _ _ _ Returned))as Before.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeG7 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(YeG6 s t addr rv observe Preserve(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd7h input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,Yen en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yu2 en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeF6 input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeF9 input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QCi.
Module QG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCi Qtx Qqq Qfc QD1 Qav QbJ QFd Qez QsO QsG Qbo Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz QAD Qeb QDk Qcy QaV Qac Qbm QgG QuU QbT Qaj Qan Qcz QCn Qog Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya1 s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHl bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeG8 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached(Yi guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yv1 in Run,Site,Witness.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeG7 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out Ygj b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yae _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeFj start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.
End ActiveAccountLookup.
End QG7.
Module Qkh.
Import Base.
Import panLang.
Import panSem.
Import QJ QaN Qbp QN Qao.
Section Prefix.
Variable mark:prog 64->bool.
Definition YeG9 p q:=p=q \/q=before_mark mark p.
Lemma YeGA {F} p q(s t:state 64 F)a:YeG9 p q ->child_run q s a t ->exists b,child_run p s b t/\YeG9 b a.
Proof.
intros[->| ->]Step;[exists a;split;[exact Step|left;reflexivity]|].
destruct p;cbn[before_mark]in Step;match type of Step with context[if ?cond then _ else _]=>destruct cond eqn:Test end;try solve[inversion Step];try solve[exists a;split;[exact Step|left;reflexivity]].
all:inversion Step;subst;try first[eexists;split;[eapply dec_run;eassumption||reflexivity|right;reflexivity]|eexists;split;[apply seq_left_run|left;reflexivity]|eexists;split;[eapply seq_right_run;eassumption|right;reflexivity]|eexists;split;[eapply bound_run;eassumption|left;reflexivity]|eexists;split;[eapply continuation_run;eassumption||reflexivity|right;reflexivity]].
Qed.
Lemma YeGB p q f args:YeG9 p q ->YN q f args ->YN p f args.
Proof.
intros[->| ->]Call;[exact Call|];destruct p;cbn[before_mark]in Call;match type of Call with context[if ?cond then _ else _]=>destruct cond end;exact Call||contradiction.
Qed.
Theorem YgQ {F} root(start s:state 64 F)p u q f args:reached root start p s ->reached(before_mark mark p)s q u ->YN q f args ->exists site,reached root start site u/\YN site f args.
Proof.
intros Orig R.
assert(Images:exists site,reached root start site u/\YeG9 site q).
{ induction R as[|a v b t At(site&Path&Rel)Step].
- exists p;split;[exact Orig|right;reflexivity].
- destruct(YeGA _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
destruct Images as(site&Path&Rel);intro Call;exists site;split;[exact Path|exact(YeGB _ _ _ _ Rel Call)].
Qed.
End Prefix.
End Qkh.
Module Qob.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG7 QE9 Qvj Qep Qhz Qb7 Qa7 Qbi Qbv Qag Qsh QrH QAR Qkh QaT QCi Qtx Qqq Qfc QD1 Qav QFd Qez QsO QsG Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz QAD Qeb QDk Qcy QaV Qac Qbm QgG QuU QbT Qaj Qan Qcz QCn Qog Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yo7 input ctxt s0 k out p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out p s ->installed_key_address s.
Proof.
intros D start Out Site;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good Bad Out)as(q&st&Mark&Visit&Tail).
pose proof(Yc4 Yd4 _ _ _ _ C Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&Sk).
pose proof(Yn _ _ _ _ _ _ Tail Site)as Full.
pose proof(YP _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keys&_).
exists bs;split.
- rewrite(proj2(Yal _ _(proj1 Qsh.block_pointer_after_init)_ _ _ _ Cs(proj2 Qsh.block_pointer_after_init)Full));exact B.
- rewrite(proj2(Yal _ _ Keys _ _ _ _ Cs Stable Full));exact Sk.
Qed.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya1 s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHl bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrY:= (Yi guestFn_get_code).
Theorem YeGC input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YrY s ->active_catalog s ->evaluate(YrY,s)=(Some(panSem.Return rv),t) ->active_catalog t/\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo7 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yvg input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YeDv s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_).
split.
2:{ intros a Low Early;exact(YdbI s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycx parts records zones b n ->Ycx more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YRK in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YeGD input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YrY s ->active_catalog s ->evaluate(YrY,s)=(Some(panSem.Return rv),t) ->active_catalog t.
Proof.
intros D start Out Site Catalog Run.
exact(proj1(YeGC input ctxt s0 k out s t rv D Out Site Catalog Run)).
Qed.
Theorem YeGE input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached(Yi guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeG8 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeGC input ctxt s0 k out code_entry post v D Out(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
Theorem YeGF input ctxt s0 k out s t addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Run Time.
exact(proj1(YeGE input ctxt s0 k out s t addr lower rv(fun _=>True)D Out Site C Bound Front Lo Near Addr U P(fun _ _ _ H=>H)I(fun _ _ _ _ _ _ _ H=>H)Run Time)).
Qed.
End ExternalCode.
End Qob.
Module Qauz.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import QjR Qc2 Qib QnF Qbs Qae Qai Qem QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeGG {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->YHA s bs pl rows n bo arr ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run a Low Early.
destruct(YtW start s t lower M B At U P Time Run)as(base&H&_&_&_&_&Keep).
destruct I as(hp&log&buf&items&r&H' &_&_&_&_&_&_&_&_&Ranges&_).
assert(Top:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Ranges bs 80(or_introl(conj eq_refl eq_refl)))))).
unfold Yo in H,H';rewrite H in H';injection H' as<-.
exact(Keep a Low ltac:(lia)).
Qed.
End Qauz.
Module Qav0.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qahn Qii Qrh Qa4 Qcz Qgc Qgn Qae Qad QiQ Qcy Qag ProtectedGlobal QU Qai Qaj Qav Qac Qaa QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Theorem YeGH input ctxt s0 k sys s t hp target lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys after_block_read s ->Ya sys(strlit "target")target ->Yo s hp ->w2n target+8<=w2n hp ->w2n hp<=w2n Yz ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t target=memory s target.
Proof.
intros D start Sys At Target Hp Fit Top U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Y4P start sys target M(Yae _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YP _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yh)by(rewrite<-(Ylt _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals s)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)body sys after_block_read s Cs ltac:(vm_compute;reflexivity)At)),
(proj2(Yal _ _(proj1 nibble_key_checked)YC1 post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib. }
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
apply(YjW s t target rv(YP _ _(proj1 M)_ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib target lower rv D Root Hp Top Fit N Nlo Sp U P Run Time).
Qed.
End Qav0.
Module Qr7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qp3 QaRX Qahb QqW QpV Qrh Qjg Qcz Qii Qan Qac QeE Qa4 Qa6 Qaz Qag QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst YcbN.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Example system_builder_key_checked:keeps_key YbC Yhr body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YVW {F}(s t:state 64 F)p:code s=Yh ->reached body s p t ->FLOOKUP(globals t)YbC=FLOOKUP(globals s)YbC.
Proof.
intros C At.
exact(proj2(Yal _ _(proj1 builder_key_checks)_ _ _ _ C system_builder_key_checked At)).
Qed.
Record system_builder_geometry {F}(s:state 64 F)(bs tx arr buf:word 64)(floor:N):Prop:={
system_builder_key:FLOOKUP(globals s)YbC=Some(ValWord buf);system_builder_storage_key:Yak bs tx;system_builder_storage_key_bound:w2n(YE bs)+64<=w2n arr+128;system_builder_buffer_order:w2n arr+128<=w2n buf;system_builder_buffer_alignment:aligned 3 buf;system_builder_buffer_bound:w2n buf+64<=w2n tx;system_builder_floor:w2n arr+128<=floor
}.
End Qr7.
Module Qav1.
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
Import QnD Qob QCi Qca Qez Qb1 Qar Qahn QGu QiH Qc2 Qwr Qfc Qauz Qav0 QaZ Qan QbT QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qav QrH Qa6 Qa7 Qcy Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Theorem YeGI input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yll ready/\
evaluate(Yll,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock ready/\w2n YG<=w2n bs/\Yak bs tx/\w2n arr+128<=floor/\
w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeG2 start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(Yx0,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys Yx0 mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhL _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7D input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y4P start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YRF true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeGG start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeGE bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(Yn _ _ _ _ _ _ Site Visit)
(YHl bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGH input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yak bs tx)by(unfold Yak;lia).
destruct(YHl bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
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
End Qav1.
Module Qav2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav1 Qob Qca Qez Qtx Qb1 Qar QaA QCB QbP Qa6 QrH QbT Qa7 QQC QK5 QOD QPv Qbz QiH Qdm QaX Qbf QQw QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qae Qav Qan QtD QaH QY QahH Qdw Qbw QaiI Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Example system_constructor_catalog_globals:forallb(fun k=>tail_key_check k 6 YGu Yll)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeGJ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\
w2n YG<=w2n bs/\Yak bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ygd wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan wrapper msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeGI input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7m YGu Yll Yhl ready extlast rv
returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y1k sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YczU input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQw.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHU _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeFa ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeFi ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YczZ ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdZV _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvN sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbK start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
Theorem YeGK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,reached body sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\
w2n YG<=w2n bs/\Yak bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ygd wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan wrapper msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeGJ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(w_wrapper&w_last&w_msg&w_tx&w_log&w_buf&w_directory&w_floor&w_fence&w_first&_&Result).
exists w_wrapper,w_last,w_msg,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qav2.
Module Qav3.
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
Import Qauy Qc0 QbF Qav2 QYi Qca Qez QaA Qb1 Qar Qo9 QJ6 Qmi QB1 Qa6 QxS QbN Qdm Qbr QaK QiV Qe6 QcH Qfc Qbc Qan QbT Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qav QY Qbo QZ QbB QaV QtD QaH Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Theorem YeGL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ycj process/\
evaluate(Ycj,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfb before/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yg1 process msg te/\
Yak bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfZ process msg bs/\
Ygd process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaT process bs tx msg fence first owns/\
(YaT mid bs tx msg fence first owns ->Ygd mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT returned bs tx msg fence first owns/\
Ygd returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeGJ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YIt start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Y8T input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd7z input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeS _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Yfh val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeG0 wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YAk call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)R)as(process&mid&frame&top&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y5w wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YCg wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YOU wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y0H wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yg1 process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaO _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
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
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
Theorem YeGM input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ycj process/\
evaluate(Ycj,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfb before/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yg1 process msg te/\
Yak bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfZ process msg bs/\
Ygd process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaT process bs tx msg fence first owns/\
(YaT mid bs tx msg fence first owns ->Ygd mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT returned bs tx msg fence first owns/\
Ygd returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeGL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(w_process&w_mid&w_frame&w_msg&w_te&w_wrapper&w_returned&w_before&w_last&w_packet&w_tx&w_log&w_buf&w_directory&w_floor&w_fence&w_first&_&Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qav3.
Module Qav4.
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
Import Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA Qc0.
Import Qou Ql7 Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Import Qoy Qaq QCw Qf0 Qcq Qcm QbF.
Theorem YeGN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->exists hp r,Yo s hp/\w2n hp<=w2n Yz/\Yx r=tab/\Ybd s hp r/\
Yaw owns r/\forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r R)as(Ready&Sep).
exists hp,r;repeat first[assumption|split|congruence].
Qed.
End Qav4.
Module Qav5.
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
Import QgN Qc0 Qbh QaI Qard Qcp QjS Qare Qart Qars Qarr Q2M QiQ Qaru QuY QLz Qarw Qarx Qxz QbP Qarz QeE Qas0 Qjw Qew Qck QdR QaV QfZ Qou Qas1 Qas2 Qc6 Qgg QeQ Qoy Qc1 QlG Qeu Qc9 Qb9 Qa9 Qav4 Q70 QrL Qab Qau QK5 Qbr QuT Qfn QmT Qbo QsL Qbf QjF Qaut QmJ.
Definition YeGO {F}(s:state 64 F)bs bo out address:=forall hp r,Yo s hp ->Yor s hp bo out bs r ->Yx r=address ->forall b n,YFa bs r b n ->YV b n out 96.
End Qav5.
Module Qav6.
Import Qbo Qad QZ Qae QNF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QbB Qap QcH QCb Qdq QiT Qaf Qe2 QdL Qaa Qaj Qai QbE QaK Qfe QjL Qe9 Qac.
Import Parameters SourceSemantics.
Local Opaque Yh guestAst evaluate.
Import Qmi Qrn QuT QlW QaX Qdg QY Qb1 QgN QK5 Qa2 Qab.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycj&&call_global_check k(preserves_key k 10)Yfv.
Definition YeGP:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts"].
Example opening_catalog_names_kept:forallb opening_group_key YeGP=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qby Qac3 Qky Qac4 QaA Qcx Qav Qno Qkl Qau QAl QjF Qfc Qas1 Qav5.
Lemma YeGQ input ctxt s0 k lower s t frame msg hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last/\Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Yl6 after frame/\
Yj after frame 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp/\(forall key,List.In key YeGP ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart) ->Ydf after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgK _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycj s)Run)as(b&z&Path&At&_&E).
destruct(YrC _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(YjU _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YP _ _ C _ _ Root)as Cb;pose proof(Yaj _ _ _ _ _ _ _ _ _ Cb Ybpv L)as ->.
destruct(Yfh v(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQG 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0n _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YBh _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1R input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd3b s b msg Path Msg)as(Bm&Mem).
destruct(YWT input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link&Heap).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(Yn _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YWU e mid _ Body)as Spent.
pose proof(Y3I start e(lower+1)M(Yae _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YG7 e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&ScratchHi&_).
pose proof(proj1(Ybpf e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y41 _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycj s root_open b)in Steps.
assert(Keys:forall key,List.In key YeGP ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbI key _(Ybx key 10)Yfv Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YHU _ _ _ _ _ _ _(YP _ _ C _ _ Site)Prefix Steps). }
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
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Yaa(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Yaa;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Yd8W input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.
Lemma YeGR input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->Ya1 s bs pl rows n bo arr tx log builder ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Yl6 after frame/\
Yj after frame 112=panSem.Word msg/\Yg1 after msg te/\Ya1 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\(forall key,List.In key YeGP ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,YcW s bs pl rows n bo arr tx log builder msg fence first ->Ydf after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp&old&fresh&H&Al&Hi&_).
destruct(YeGQ input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)as(after&last&At&Ev&Cut&Exit&Cur&Names&Layout&Packet&Link&Keep&Fr&Keys&Handles).
assert(Env:Yg1 after msg te).
{ destruct Fields as(Sized&OrderEnv&Cell&Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Cell|rewrite Yq by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y5w s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yd8X s bs tx msg fence first _ Warm)]].
Qed.
End Qav6.
Module Qav7.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav6 Qez Q5P Qauv Qc0 QacU Qb1 Qar Qtx QtD QaH QZ QaA Qae Qbo Qky Qe2 Qrn QdL Qmi Qe9 QaK QB1 QbP Qai QaB Qac QU QY Qaj QN QT QJ Qaf QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YeGS input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->YaT s bs tx msg fence first owns ->YfZ s msg bs ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\Yl6 after frame/\Yj after frame 112=panSem.Word msg/\
Yg1 after msg te/\Ydf after frame msg/\YfZ after msg bs/\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT after bs tx msg fence first owns/\
Ygd after bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YAY s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeGR input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YOU s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y0H s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
pose proof(YeFr s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yan s msg 152 first ->Yan after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem YeGT input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->YaT s bs tx msg fence first owns ->YfZ s msg bs ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\Yl6 after frame/\Yj after frame 112=panSem.Word msg/\
Yg1 after msg te/\Ydf after frame msg/\YfZ after msg bs/\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT after bs tx msg fence first owns/\
Ygd after bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YeGS input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after&last&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);intros a Bound;apply Keep;lia.
Qed.
End Qav7.
Module Qav8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qez Qauv QFo Qc0 QacU QbP Qb1 Qar Qtx QtD QaH QCi QaA Qbo Qky Qe2 Qmi Qga Qjz Qe9 QaK QB1 QD9 QvW Qbl QtA Qg2 Qa2 Qdj QbY QaF Qah QQw Qbf Qae QY QN QT QJ Qaf QQ QG Qab Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YeGU {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->YBS false s s t(ValWord child) \/exists raised dispatch ended val finish,
(reached Yay s YaI dispatch/\
evaluate(YaI,dispatch)=(Ydy raised val,ended) /\Yl finish=Yl ended/\
YBS raised s finish t(ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yj dispatch child 112=Word msg/\
YfZ dispatch msg bs/\Ydf dispatch child msg/\
Ya1 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT dispatch bs tx msg fence first owns/\
Ygd dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan dispatch msg 152 first) /\
YF finish child/\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached Yay s preparation s/\
reached preparation s YaY depth/\Yy depth=Yy s/\
reached YaY depth YaI dispatch/\Yl dispatch=Yl depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M(Rec&Ev&_)Link(Size&Gap&Env&Zero)Inputs Handle Cover Warm C Run.
destruct(Yd9Y s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)];[now left|right].
pose proof(Yn _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
destruct(YPE raised depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yo depth hp)by(unfold Yo;now rewrite Globals).
pose proof(YbD _ _ _ _ Depth)as Domain.
pose proof(QQw.reached_byte_order _ _ _ _ Depth)as Byte.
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
pose proof(YeFr s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(Yag false))Globals))as Kept.
destruct(@YEm F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE&Bound).
pose proof(Yoe dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:YfZ dispatch msg bs).
{ change(YfZ(Yl dispatch)msg bs);rewrite Frame;change(YfZ depth msg bs).
unfold YfZ,Yj in*;now rewrite Mem. }
assert(WarmHandle:Ydf dispatch child msg).
{ change(Ydf(Yl dispatch)child msg);rewrite Frame;change(Ydf depth child msg).
unfold Ydf,Yj in*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:Yj dispatch child 112=Word msg)by(change(Yj(Yl dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:Yan s msg 152 first ->Yan dispatch msg 152 first).
{ intros Slot;change(Yan(Yl dispatch)msg 152 first);rewrite Frame.
change(Yan depth msg 152 first).
destruct Slot as[D F'];split;[now rewrite Domain|unfold Yj in*;now rewrite Mem]. }
assert(ChildFinish:YF finish child).
{ unfold YF.
rewrite(YbI _ _(@YmU F _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ed. }
assert(DepthSlots:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite<-Globals;apply(Yd9a depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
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
End Qav8.
Module Qav9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qez Qauv QFo Qc0 QacU QbP Qb1 Qar Qtx QtD QaH QCi QaA Qbo Qky Qe2 Qmi Qga Qjz Qe9 QaK QB1 QD9 QvW Qbl QtA Qg2 Qa2 Qdj QbY QaF Qah QQw Qbf Qae QY QN QT QJ Qaf QQ QG Qab Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qav8.
Theorem YeGV {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->YBS false s s t(ValWord child) \/exists raised dispatch ended val finish,reached Yay s YaI dispatch/\
evaluate(YaI,dispatch)=(Ydy raised val,ended) /\Yl finish=Yl ended/\
YBS raised s finish t(ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yj dispatch child 112=Word msg/\
YfZ dispatch msg bs/\Ydf dispatch child msg/\
Ya1 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT dispatch bs tx msg fence first owns/\
Ygd dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan dispatch msg 152 first) /\
YF finish child/\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached Yay s preparation s/\
reached preparation s YaY depth/\Yy depth=Yy s/\
reached YaY depth YaI dispatch/\Yl dispatch=Yl depth).
Proof.
intros M Layout Link Empty Inputs Handle Cover Warm Catalog Run.
destruct(YeGU s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
M Layout Link Empty Inputs Handle Cover Warm Catalog Run)as[Skip|(raised&dispatch&ended&val&finish&Facts&Outcome)].
- now left.
- right;exists raised,dispatch,ended,val,finish;exact Facts.
Qed.
End Qav9.
Module QavA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QFo QaA Qar Qeb Qaz QDk Qcy QiQ QaB QaV Qac QaZ QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,Yl t=Yl s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F)addr rv:mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(YaD(YdZ 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmT opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4s _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm(AtFrame u m Frame U)Ticket Key Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Ypq _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me(AtFrame z en Entry Zt)Ticket Ae Record)as Ft.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem YeGW ceiling(s t:state 64 F)addr rv:mapped s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YeFy bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(YeFz bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)s t addr rv).
Qed.
End OwnedAccountLookup.
End QavA.
Module QavB.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsO QsG Qez QtD Qm0 Qd8 QdW Qdh Qfd Qig QbP Qb1 Qar Qas Qaq Qa3 Qae Qad Qcz Qgc Qgn Qcy QCn Qog Qan Qaj Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qag.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YeGX input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->Ygd en bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ygd last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,Yen en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yu2 en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeF6 input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YeF9 input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjW en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yen en hp directory parts records zones b len ->forall a,YB b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Ynk en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
apply(YeFZ en last hp top directory parts parts records zones ceiling item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yhi _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QavB.
Module QavC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QavA QavB QaA QacU QQD Qez QsO QsG Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz Qcy QuU QbT Qaj Qan Qcz Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Theorem YeGY input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(YeGW bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yoe en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd8Z input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeGX input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End QavC.
Module QavD.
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
Import QavC QFo Qtx Qqq Qfc QD1 Qav Qez QaA QAI Qbo QacU Qar Qb1 Qaz QbT Qaj Qan QbJ Qac QgG Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Theorem YeGZ input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yi guestFn_get_account)s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yv1 in Run,Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(YeGY input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yoe b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YHE b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeFi b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End QavD.
Module QavE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QFd QtD QDa Qb1 Qas Qar QiS Qaz QgJ Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qae Qb3 Qaq Qeb QnK QaH Qac QY QU QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YeGa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in
let addr:=YE bs in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycz addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(YnA addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YAk s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Yd0S en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YeFv en fin bs pl rows n bo arr tx log buf cell directory floor
false row(Yx item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya1(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YAk fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End QavE.
Module QavF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau5 Qob QavE Qq7 QauD Qfd Qez Qm0 QtD QdW Qdh Qig QbP Qep QgJ Qb1 Qar Qaz QbA Qa3 Qas Qaq Qbb Qae QrH QbT Qaj Qah QN QT QJ Qaf QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YeGb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in
let key:=YE bs in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n key)52 ->Ya1 t bs pl rows n bo arr tx log builder/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,Yen s hp directory parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YCc s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y4O s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(YeBx s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeC7 s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YeDn s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
refine(YeFZ s t hp hp directory parts parts records zones ceiling item
Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Yde s hp item b len Ready Seg)as(L&H).
apply Around;right;lia.
Qed.
Theorem YeGc input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_code)s ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo7 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yvg input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeDX s t(YE bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(YeGb s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(YeGb s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(YeGa u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YQ _ _ _ _ Mark Mu)as Mm.
exact(YeGb mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End QavF.
Module QavG.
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
Import QavD QFo QavF QtD QTi Qez QaA Qa6 QZC Qga QacU Qar Qaz QbT Qaj Qan Qfc QgG Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Theorem YeGd input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
(forall a,Ykz dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YeGZ input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yoe code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YeGc input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd9W input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YAk post t bs pl rows count bo arr tx log buf cell directory floor ceiling(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QavG.
Module QavH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qob QCi Qez Qb1 Qar QB1 Q6s Qga Qjz QMr Qnm QiH Qap QaH Qbl QbT Qan Qaz QY Qac QaB Qai QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QTi QavG QFo QacU QtD QZ QlP Qky Qi0 QBc Qcc Qag Qc0 Qa6 Qcm Qbf Qgr Qb3 Qaq Qbq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation ext:= (Yi guestFn_ext_code_of).
Definition Ywu:=local_tail YGA.
Theorem YeGe input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->exists post last YIG,reached YaI s Ywu post/\
evaluate(Ywu,post)=(Ydy raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan post msg 152 first/\Ydf post child msg/\
YaT post bs tx msg fence first owns.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycg s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YEq raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YEL s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Ywu,call)=(Ydy raised rv,end_))in R.
destruct(YEN raised YaI s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (YhT(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaT ent bs tx msg fence first owns).
{ change(YaT(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycz ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxw bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:Ygd ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YAk s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeGd input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaT post bs tx msg fence first owns).
{ change(YaT(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yoe post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YAk ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Observed:forall a,Ykz s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- split;[|exact FinalTables].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yal _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yts child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QavH.
Module QavI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qac7 QWJ Qtx Qb1 QtD Qez Qar Qap QZ QaY Qae Qad QQ QG QN QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeGf {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yd8L fee,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YeFi s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QavI.
Module QavJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qac8 Q68 Qc0 QaA Qbd Qbs Qas QaW Qbq Qa9 Qf6 Qa3 Qaq Qae Qad QaH QWJ Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeGg {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->exists hp old fresh warm,Yo s hp/\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
YdQ s hp owns((old++fresh)++warm) /\
List.NoDup(map Yx((old++fresh)++warm)) /\
forall peer b len a,List.In peer((old++fresh)++warm) ->Yx peer<>tab ->YZ peer b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G Run.
destruct(Yd8M s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
destruct G as(hp&old&fresh&warm&Ptr&A&Limit&Bs&Tx&Msg&Top&End&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds).
destruct(Ybn _ _ _ _ _ Warm(or_introl eq_refl))as(pre&item&post&Found&Row).
pose proof Row as((_&Field) &Width&Stride).
change(Yj s msg 152=Word(Yx item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:YaB setter hp item).
{ change(YaB(Yl setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(Yl setter));rewrite Input;exact M. }
assert(P:Yo setter hp).
{ change(Yo(Yl setter)hp);rewrite Input;exact Ptr. }
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact Block|split;[exact Tr|split;[exact Warm|split;[exact Group|split;[exact Unique|]]]]]].
intros peer b len a InPeer Diff Segment Cell.
pose proof(proj1(proj1 Group peer InPeer))as ReadyPeer.
pose proof ReadyPeer as(Floor&W&Str&Contents).
destruct(Yhi _ _ _ _ _ _ Contents Floor Str b len Segment)as(Low&Length&High).
assert(Away:forall c bytes,YZ item c bytes ->YV b len c bytes).
{ intros c bytes Chosen.
exact(proj2 Group item peer InItem InPeer ltac:(congruence)b len c bytes Segment Chosen). }
change(memory(Yl t)a=memory(Yl s)a);rewrite Output,<-Input.
exact(Yd8f setter last hp item key(n2w 1)rv b len R Ms P Limit
ltac:(now rewrite<-Addr)Key V Low Length High Away SetRun a Cell).
Qed.
End QavJ.
Module QavK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q68 Qac9 QavJ QacU Qc0 QaA Qb1 Qar Qez Qdh Qjs QdW Qig Qm0 QtD Qfd Qd8 QkS QTx Qcj Qa9 Qbd Qbs QaW Qcm Qbq Qas Qa3 Qb3 Qaq Qae Qad QaH QWJ Qip Qrj Qdk QaS Qag QbP Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YeGh f:=bool_decide(f=strlit "warm_address") ||setter_family f.
Example warm_catalog_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YeGh)(functions guestAst) &&keeps_key k YeGh delegated_warm)
[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeGi {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->ceiling<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd8N s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd8M s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YGG(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yar _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YB b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd8g s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeGg s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya1 s bs pl rows n bo arr tx log builder)by(exact(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:YdQ s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Yp3 s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yx r<>tab).
{ destruct(Ybn _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj s msg 152=Word(Yx selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yx pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yx(old++fresh)++map Yx pre)
(map Yx post)(Yx selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(YeC2 s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,Yen s hp directory segments records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Ynk s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1 Reads b len D);lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(YfL s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yhi _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2 Reads item Index Ready b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Yps s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros high post fresh' H' B' T' G';unfold Yo in H';unfold Yo in Top.
rewrite Top in H';injection H' as<-.
destruct(Yp3 t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(YeFZ s t hp top directory segments segments records zones ceiling item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QavK.
Module QavL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacA QavI QavK QtD Qtx QaA Qc0 QacU Qar Qap QaH QWJ Qt4 Qez Qae Qb3 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeGj {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaT copied bs tx msg fence first owns ->Ygd copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
Ygd warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Yoe copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(Yd8h copied last child first key bs tx msg fence first owns(fun s=>Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
(fun s=>Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
exact(proj2(YeFi copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge Before.
pose proof(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(YeGf s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write Before.
exact(proj2(YeGi s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End QavL.
Module QavM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QavH Qez Qb1 Qar Qtx QtD QaH QZ Qky Qap Qbl QbP QKN Q9b QWJ QacH QacB Qac1 QbF Qjz Qac6 Qt4 Qbb Qac Qaa QJ Qaf QQ QG QN QT QavL Qc0 Qb3 QaA QY Qae Qad QQw Qbf QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeGk {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Ywu s Yfl gate/\Yl t=Yl ended/\
Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\
YaT gate bs tx msg fence first owns/\
evaluate(Yfl,gate)=(Ydy raised rv,ended) /\
((raised=false/\Yd8k gate ended gate false rv/\
Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/exists end_arm key stop copied last,reached Yfl gate Ykt copied/\
evaluate(Ykt,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\
w2n key+24<=w2n stop/\
YaT copied bs tx msg fence first(Yah owns key stop) /\
Ya1 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan copied msg 152 first/\Ydf copied child msg/\Yd8k gate ended end_arm raised rv/\
(raised=false ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\
Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\
YaT warmed bs tx msg fence first(Yah owns key stop) /\
Ygd warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Theorem YeGl {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydf s child msg ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YaT s bs tx msg fence first owns ->evaluate(Ywu,s)=(Ydy raised rv,t) ->YeGk s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YeGk.
change(evaluate(Yd4B,s)=(Ydy raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd4B s Yfl gate/\
Ya gate(strlit "msg")msg/\Yl gate=Yl s/\
evaluate(Yfl,gate)=(Ydy raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply Yd8E|eapply YJQ];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya1(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YAk s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydf gate child msg).
{ change(Ydf(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaT gate bs tx msg fence first owns)by(change(YaT(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]].
destruct(YHv gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQw.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeFi gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKL gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YeGj copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrX hp stop owns Al Room).
Qed.
End QavM.
Module QavN.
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
Import QavG QFo QtD Qac6 QacH QCe QWJ Qt4 QaA QbF Qar Qc0 Qb3 Qaz Qga Qa6 QbT Qaj QaV QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Theorem YeGm input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yah base key stop in
Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\
evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(YeGd input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
exact(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QavN.
Module QavO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qauu QtD QbP QacE QacG QacW Qac6 Qga QbY Qap QZ QWJ QZ8 Qag ProtectedGlobal Qa2 QY Qc0 QaA Qar Qbf Qae Qad Qac Qai QaB QaP Qab QN QT QJ Qaf QQ QG Qaa QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example delegated_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 0)Yoa)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 6)YfD)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdT child.
Hypothesis Fr:YH child.
Hypothesis Link:Yj en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaI en p s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k depth)p(Check k In)s t _(YP _ _(proj1 M)_ _ At)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YeFp s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YeGn(s t:state 64 F):reached YaI en Yoa s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yoa,s)=(None,t) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd8s en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem YeGo(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaI en ->reached YaI en YfD s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd8v start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YSe start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QavO.
Module QavP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavM QavN QavO QavH QtD Q5P QZ8 QFo QacB Qac1 Qac6 QWJ QbY Qap Qbl Qga Qjz QaA Qc0 QbF Qar Qa6 Qaz QbT Qaj Qav QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Theorem YeGp input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Ywu post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yj dispatch child 112=Word msg ->evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YeGk post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaT ended bs tx msg fence first base/\
Ygd ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaI dispatch YfD s ->YaT s bs tx msg fence first base ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YfD,s)=(Some(panSem.Return rv),last) ->YaT ended bs tx msg fence first base/\
Ygd ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intros s At Tables Catalog Final.
destruct(YeGo dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split.
- change(YaT(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YAk last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before). }
destruct Cases as[(_& (At&Eval) &Group&Catalog)|
(end_arm&key&stop&copied&result&Copied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YeGm input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_&Tables&Code).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YeGn dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval].
+change(YaT(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAY tail bs tx msg fence first owns base Cover AfterTables).
+exact(YAk tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QavP.
Module QavQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QD9 QXv Qauv Qc0 QbP QtD QaA Qb1 Qar QacU QaF Qbo Qae Qe9 QaK QQw Qah Qaa Qac Qbf QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeGq {F}(after finish final:state 64 F)child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YBS false after finish final(ValWord child) ->YF finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->YaT finish bs tx msg fence first owns ->Ygd finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
Ygd launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish.
Proof.
intros Cover(launch&At&Data&Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbD _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QQw.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Top:Yo launch hp)by(unfold Yo;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(YeFs finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(Yag false))Names))as(Warm&Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YF;now rewrite Names|]]].
exact(conj Warm(conj Before Mem)).
Qed.
End QavQ.
Module QavR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QavM QacC Q5P Qt4 QtD Qtx QaA Qb1 Qar Qc0 QacU Qae Qad QG Qab QQ QN QT Qaf QJ Qah Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeGr {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YeGk s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate&ended&Here&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaT(Yl t)bs tx msg fence first owns).
rewrite Exit;exact(Yd8p gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Ykt,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd8o copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&ws&Ptr&Al&High&_).
assert(Top:Yo last h)by(unfold Yo;rewrite Globals;exact Ptr).
pose proof(proj2(YeFi copied last h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(YAk last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End QavR.
Module QavS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Yl6 s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Yl6 t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbK _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yj in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QadO QacD Qc0 Qad Qae Qab QK5 Qa2 Qd2.
Lemma heap_away_child child a:YH child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L&Bound&_)Low i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma YeGs {F}(s t:state 64 F)child a:mapped s ->YH child ->YF s child ->w2n a<scratchStart ->evaluate(YdE7,s)=(None,t) ->locals t=locals s/\YF t child/\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yh(strlit "refill_frame_state_gas")=Some([],(Yi guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in*.
destruct(YCC en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YCC en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(Yi guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(YF mid child);unfold YF;rewrite(YbI _ _(Ybx _ 0)_ Check en mid _(proj1 M)Body);exact Ev|].
apply(Yay9 en mid child left spill v Ev L0 S Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YeGt {F}(s t:state 64 F)child err a:mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->w2n a<scratchStart ->evaluate(YdE8,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yh(strlit "frame_halt")=Some([(strlit "err",One)],(Yi guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YCC en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YCC en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(YayA en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YeGu {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n a<scratchStart ->a<>(msg+n2w 48)%w ->evaluate(YxH,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfs(strlit "ev")200)(Const(n2w 0)))(Seq YdE7(Seq YdE8 YdEB))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybl _ _ _ _ First)as(Lu&Gu),(Ybl _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbK _ _ _ _ _ _(Ybe s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&_&Wu).
destruct(YbK _ _ _ _ _ _(YdC u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YQ _ _ _ _ First M)as Mu;pose proof(YQ _ _ _ _ Second Mu)as My.
destruct(YeGs y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeGt z last child err a(YQ _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YbkF YdEB last a(proj1(YQ _ _ _ _ Halt(YQ _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdEB eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply(heap_away_child child a Fr Low);lia].
Qed.
End QavS.
Module QavT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Yl6 s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Yl6 t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbK _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yj in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QadO QacD Qc0 Qad Qae Qab QK5 Qa2 Qd2 QavS Qac Qdj QadM QadN QadP QBZ Qai QjL QAI.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeGv {F}(s t:state 64 F)child bs tx msg fence first owns bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->evaluate(YxH,s)=(Some(panSem.Return rv),t) ->YaT t bs tx msg fence first owns.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbI k _(Ybx k 4)YxH Checks s t _(proj1 M)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd8q s t bs tx msg fence first owns hp hp[48]_ Reg G H _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- intros i[<-|[]];lia.
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- intros a Bound Away;exact(YeGu s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48(or_introl eq_refl))Run).
Qed.
Theorem YeGw {F}(start h t:state 64 F)lower child bs tx msg fence first owns rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->owns fence(w2n first-w2n fence) ->YaT h bs tx msg fence first owns ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->YaT t bs tx msg fence first owns.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdE6 start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdE5 h t _ Run)as(err&Err).
destruct(YdE4 h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaD journal_call YxH h t _ eq_refl End)as(u&Call&Rest).
destruct(YdEE h u(proj1 Mh)Snap Call)as(Frame&Names).
assert(Gu:YaT u bs tx msg fence first owns)by(change(YaT(Yl u)bs tx msg fence first owns);now rewrite Frame).
apply(YeGv u t child bs tx msg fence first owns bank err rv(YQ _ _ _ _ Call Mh)Fr);try assumption.
- change(YF(Yl u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
Qed.
End QavT.
Module QavU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavS QadN QadO QadM QadP QBZ Qdj QaF Qai Qap Qa2 ProtectedGlobal Qag Qfw QU QaB QG QQ Qab QN QT Qaf QJ Qah Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeGx {F}(start h t:state 64 F)lower child msg rv keys:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)keys=true ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
(forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdE6 start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdE5 h t _ Run)as(err&Err).
destruct(YdE4 h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaD journal_call YxH h t _ eq_refl End)as(u&Call&Rest).
destruct(YdEE h u(proj1 Mh)Snap Call)as(Frame&Names).
pose proof(YQ _ _ _ _ Call Mh)as Mu.
split.
- intros k I;rewrite forallb_forall in Check.
rewrite(YbI k _(Ybx k 4)YxH(Check k I)u t _(proj1 Mu)Rest).
now rewrite(f_equal(@globals _ _)Frame:globals u=globals h).
- assert(Evu:YF u child)by(change(YF(Yl u)child);now rewrite Frame).
assert(Msgu:Ya u(strlit "msg")msg)by(unfold Ya;now rewrite Names).
assert(Banku:Ya u(strlit "prep_reservoir")bank)by(unfold Ya;now rewrite Names).
assert(Erru:Ya u(strlit "perr")err)by(unfold Ya;now rewrite Names).
intros a Older Away;rewrite(YeGu u t child msg bank err rv a Mu Fr Evu Msgu Banku Erru Older Away Rest).
now rewrite(f_equal(@memory _ _)Frame:memory u=memory h).
Qed.
End QavU.
Module QavV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavT QavU Qauu QtD Qtx QaA Qb1 Qar QbP Qai QaF QadM Qdj QBZ Qad Qae Qap QZ Qc0 Qa2 ProtectedGlobal Qag QU QG QQ Qab QN QT Qaf QJ Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeGy:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example cleanup_checks_catalog:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)YeGy=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeGz {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->YaT h bs tx msg fence first owns ->Ygd h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeGw start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(YeGx start h t lower child msg rv YeGy cleanup_checks_catalog
M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YeFp h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left))_).
intros a Older Away;apply Words.
+change(w2n hp<=scratchStart)in Hi;lia.
+intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QavV.
Module QavW.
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
Import Qauy Qc0 QbF Qav2 QYi Qca Qez QaA Qb1 Qar Qo9 QJ6 Qmi QB1 Qa6 QxS QbN Qdm Qbr QaK QiV Qe6 QcH Qfc Qbc Qan QbT Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qav QY Qbo QZ QbB QaV QtD QaH Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import QbN QVO Qaus Qbi Qck QIW Qax QJz QbC.
Local Definition outside_incorporation:=outside_names(strlit "process_unchecked_system_transaction"::YCB).
Local Lemma YeH0 {F} mark p(sys s t:state 64 F):forallb(YaG mark outside_incorporation)(functions guestAst)=true ->forallb(YaG(fun q=>negb(separated mark outside_incorporation q))(outside_names YCB))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside_incorporation q))(outside_names YCB)(Yi guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yh ->reached(Yi guestFn_process_unchecked_system_transaction)sys p s ->reached(Yi guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yi guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_incorporation q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark outside_incorporation q)) (outside_names YCB)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_incorporation p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdbA mark outside_incorporation Closed root sys p s(YTU mark outside_incorporation Closed root sys p s C Safe A Live)Hit C p t(YTU mark outside_incorporation Closed root sys p t C Safe B Live)Hit)).
Qed.
Example incorporate_once_checks:forallb(YaG YJc outside_incorporation)(functions guestAst)=true/\
forallb(YaG(fun q=>negb(separated YJc outside_incorporation q))(outside_names YCB))(functions guestAst)=true/\
excludes_site(fun q=>negb(separated YJc outside_incorporation q))(outside_names YCB)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeH1 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv before packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yfb before ->Ya before(strlit "out")packet ->w2n arr+128<=w2n packet/\w2n bs+80<=w2n packet.
Proof.
intros D start Out Site U P Cut Run S CellFit Seen Held.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeGK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YIt start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeS _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Yfh val Shape)as(packet0& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YeFl wrapper returned msg ptr packet0(proj1 Mw)Message Region Field Lo R)as(proc&mid&child&post&ended&stop&_&_&_&_&_&_&_&_&MsgEnd&_).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(pre&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct incorporate_once_checks as(One&Two&Three).
pose proof(YeH0 YJc Yfb sys _ before One Two Three eq_refl(YP _ _(proj1 M)_ _ At)Next Seen)as<-.
unfold Ya in Held;rewrite YaS in Held;injection Held as<-.
destruct Warm as(h&os&fs&ws&_&_&_&BsEnd&TxEnd&Fence&_).
lia.
Qed.
End QavW.
Module QavX.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QG Qdw Qb2 Qbi QJz QOt QgX Qdm QiH Qdg QavW QVO QaK.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Definition YeH2(p:prog 64):=match p with|Seq(If _(Raise k _)panLang.Skip)(Seq panLang.Skip(Dec _ _ _(Dec _ _ _(DecCall _ _ f _ _))))=>bool_decide(k=strlit "EvmErr") &&bool_decide(f=strlit "frame_open")
|_=>false end.
Local Abbreviation bad:=(fun p=>negb(separated YeH2 Y1T p)).
Example process_entry_unique_checks:forallb(YaG YeH2 Y1T)(functions guestAst)=true/\
forallb(YaG bad(outside_names YCB))(functions guestAst)=true/\
excludes_site bad(outside_names YCB)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeH3 {F}(s x y:state 64 F):code s=Yh ->reached body s Ycj x ->reached body s Ycj y ->x=y.
Proof.
destruct process_entry_unique_checks as(Closed&Scopes&Body).
exact(YdbU YeH2 Ycj s x y Closed Scopes Body eq_refl).
Qed.
End QavX.
Module QavY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qav7 Qav9 QavH Qca Qez Qb1 Qar QB1 Qe2 Qe9 Qga Qjz QD9 Qacf Qace QaiU QY Qbl QbY QbN Qbr QaK Qa6 QbT Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavP QavQ QavR QavV QaF Qav Qbf QQw QaA Qc0 QbF QFo Q5P QavM QtD QaH Qky Qyp Qi0 QlP QZ Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import QavX Qmi Qan Qa6 QaV.
Definition YeH4 {F}(sys:state 64 F)lower bs pl rows n bo arr cell(protect:word 64->Prop):Prop:=forall after last frame msg te tx log buf directory floor fence first target owns,
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached body sys Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->Ya sys(strlit "target")target ->Yj after msg 24=Word target ->w2n YG<=w2n bs ->Yak bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yj after frame 112=panSem.Word msg ->Yg1 after msg te ->Yan after msg 152 first ->Ydf after frame msg ->YfZ after msg bs ->Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YaT after bs tx msg fence first owns ->Ygd after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory after a.
Theorem YeH5 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(protect:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YeH4 sys lower bs pl rows n bo arr cell protect ->forall en end_ frame msg,reached body sys Ycj en ->evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),end_) ->Ya en(strlit "msg")msg ->forall a,protect a ->w2n a+8<=w2n msg ->memory end_ a=memory en a.
Proof.
intros D start Out Site U P Cut Run S CellFit Preserve en end_ frame message Enter Call Arg a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeGM input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycj process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeGS input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaO _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(en=process)by(exact(YeH3 sys en process(proj1(path_mapped _ _ _ _ Mo Site))Enter Body));subst en.
rewrite Call in Process;injection Process as<- <-.
unfold Ya in Name;rewrite Arg in Name;injection Name as<-.
change(memory(Yl end_)a=memory process a);rewrite MidFrame.
change(memory tailfin a=memory process a).
rewrite(Preserve after tailfin frame message te tx log buf directory floor fence first target owns Cover(Yn _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa Ca a Protected Low).
apply BeforeBlock;exact Low.
Qed.
End QavY.
Module QavZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qav7 Qav9 QavH Qca Qez Qb1 Qar QB1 Qe2 Qe9 Qga Qjz QD9 Qacf Qace QaiU QY Qbl QbY QbN Qbr QaK Qa6 QbT Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavP QavQ QavR QavV QaF Qav Qbf QQw QaA Qc0 QbF QFo Q5P QavM QtD QaH Qky Qyp Qi0 QlP QZ Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import QavX Qmi Qan Qa6 QaV QavY Qap QavU QaF QBZ Qdj Qad.
Theorem YeH6 input ctxt s0 k sys lower bs pl rows n bo arr cell(protect:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,protect a ->memory t a=memory s a) ->
(forall raised s t val child msg tx log buf directory floor fence first target owns,
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached body sys YaI s ->evaluate(YaI,s)=(Ydy raised val,t) ->lower<=clock t ->Ya sys(strlit "target")target ->Yj s msg 24=Word target ->YH child ->YF s child ->Yan s msg 152 first ->Yge s(child+n2w 168)%w ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yak bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a) ->YeH4 sys lower bs pl rows n bo arr cell protect.
Proof.
intros D start Sys U P Prepared Dispatch s t child msg te tx log buf directory floor fence first target owns Cover At Run Time Target TargetWord Sponge Order Floor BufLo BufFit Child Msg Layout Link Empty First Handle Inputs Group Tables Catalog a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as From.
pose proof(path_mapped _ _ _ _ M From)as Ms.
assert(Normal:forall finish,YBS false s finish t(ValWord child) ->YF finish child ->memory finish a=memory s a ->memory t a=memory s a).
{ intros finish(post&Site&Equal&Ready)Ev Same.
assert(Active:YF post child)by(unfold YF;rewrite(f_equal snd Equal:globals post=globals finish);exact Ev).
rewrite(Prepared post t child(Yn _ _ _ _ _ _ At Site)Active Ready Time a Protected),
(f_equal(fun pair=>fst pair a)Equal:memory post a=memory finish a);exact Same. }
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeGV s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ms Layout Link Empty Inputs Handle Cover Tables Catalog Run)as[Skip|(raised&dispatch&ended&val&finish&Enter&Eval&End&Journal&Ev&Slot&Recip&HandleD&Gr&Warm&Scans&Leaf&Active&Stable&depth&Prep&Depth&Same&DepthDispatch&Frame)].
- exact(Normal s Skip(proj1(proj2 Layout))eq_refl).
- assert(Dmem:memory dispatch=memory s).
{ change(memory(Yl dispatch)=memory s);rewrite Frame;exact(f_equal fst Same). }
pose proof(YaO _ _ _ _ Enter)as Limit;rewrite Run,Eval in Limit;cbn[snd]in Limit.
assert(Tgt:Yj dispatch msg 24=Word target)by(unfold Yj;rewrite Dmem;exact TargetWord).
assert(SlotOrder:Yge dispatch(child+n2w 168)%w).
{ apply(Yug start s depth dispatch lower child _ M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ From Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout Depth Same DepthDispatch).
destruct(Yts child(proj1 Layout))as(High&_);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Dispatch raised dispatch ended val child msg tx log buf directory floor fence first target owns Cover(Yn _ _ _ _ _ _ At Enter)Eval ltac:(lia)Target Tgt(proj1 Layout)Ev(Leaf First)SlotOrder Slot Recip HandleD Order Floor BufLo BufFit Warm Scans a Protected Low)as Kept.
assert(Fin:memory finish a=memory s a).
{ change(memory(Yl finish)a=memory s a);rewrite End;change(memory ended a=memory s a);now rewrite Kept,Dmem. }
destruct raised;[|exact(Normal finish Journal Active Fin)].
destruct Journal as(h&last&Visit&HF&EvalH&Tail&Names&Snap).
pose proof(YaO _ _ _ _ Visit)as HTime;rewrite Run,EvalH in HTime;cbn[snd]in HTime.
pose proof(evaluate_clock _ _ _ _ EvalH)as StartH.
assert(Ah:YF h child)by(change(YF(Yl h)child);now rewrite HF).
assert(Mh:Ya h(strlit "msg")msg)by(unfold Ya;now rewrite Names).
destruct(YeGx start h last lower child msg(ValWord child) []eq_refl M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ From Visit)ltac:(lia) (proj1 Layout)Ah Mh(Snap Stable)EvalH)as(_&Words).
pose proof Tables as(hp&os&fs&ws&_&_&High&_&_&_&Room&Fit&_).
change(w2n hp<=scratchStart)in High.
change(memory(Yl t)a=memory s a);rewrite Tail;change(memory last a=memory s a).
rewrite(Words a ltac:(lia)ltac:(intros E;subst a;rewrite Yq in Low by(pose proof(w2n_lt hp);lia);lia)).
change(memory(Yl h)a=memory s a);rewrite HF;exact Fin.
Qed.
End QavZ.
Module Qava.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QG Qdw Qb2 Qbi QJz QOt QgX.
Definition YeH7(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "execute_block") |_=>false end.
Definition YeH8:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example execute_suffix_unique_check:forallb(YaG YeH7 YeH8)(functions guestAst)=true/\
YeY(fun p=>negb(separated YeH7 YeH8 p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeH9 {F}(start s t:state 64 F):code start=Yh ->reached QG.entry_call start Yzb s ->reached QG.entry_call start Yzb t ->s=t.
Proof.
intros C A B;destruct execute_suffix_unique_check as[Closed Static].
exact(YdbB _ _ Closed QG.entry_call start Yzb s t C Static eq_refl A B).
Qed.
End Qava.
Module Qavb.
Import QaV Qac Qbc Qc5 Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaZ6 QaZ3 QcX QdS QaC QaY QaYk QeR QbT QaX5 Qg4 QaN QY.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:Ya entry(strlit "si")si ->YcyT entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached YiU entry(Yi guestFn_process_unchecked_system_transaction)sys ->exists s rows n,reached YiU entry Yas s/\reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys/\
Yl s=Yl entry/\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj&rows&n&Rslot&Nslot&Rlow&End)Bs Gap Size Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v|- _=>destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YKZ _ _ _ _ Read)as(x&X&W);unfold Ya in X;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yat;[discriminate|apply YaS]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import QfA Qaz QaiA Qava.
Theorem YeHA input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya sys(strlit "target")target ->exists s hdr pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start Yas s/\reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals s) /\YcA s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\Ysf s bs.
Proof.
intros D start Sys Cut Prior Saved Target.
destruct(YcyZ input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
destruct(Ydb6 input ctxt s0 k sys lower target D Sys Target Cut Prior Saved)as(s' &si' &unused_pl&unused_bs&unused_hp&_&_&Visit' &_&Slot&Front' &Bound&_).
assert(s'=s)by(exact(YeH9 start s' s(evaluate_decls_functions _ guestAst s0 D)Visit' Visit));subst s'.
unfold Ya in Slot;rewrite Si in Slot;injection Slot as<-.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yoc Yauo)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start YiU entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[lia|];split;[exact(Yn _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(Ysf(Yl out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaJ(w2n hdr)(globals(Yl out)));rewrite Eq;exact Floor.
+change(YcA(Yl out)hdr);rewrite Eq;exact T.
- pose proof(YaU _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfi _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qavb.
Module Qavc.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY0 QaY1 QbT Qht QMC Qcw Qai QyB Qkp Qpw QjL QaZ7 QaZ8 QeR QQJ Qdr Qa5n QCG QZ Qad QaXH QaH.
Import alignment.
Import QhR.
Import QfA Qaz Qavb.
Theorem YeHB input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya sys(strlit "target")target ->exists t hdr bo hp fp sp pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start Ysj t/\reached Ysj t(Yi guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaK t hp fp sp/\Ybz hp fp sp/\YcA t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yan t bo 64(n2w 0) /\w2n(YE bs)+64<=w2n hdr/\Ysf t bs.
Proof.
intros D start Sys Cut Prior Saved Target;destruct(YeHA input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&pl&rows&n&bs&Earlier&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtE(Seq Yp7 Ysj))s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtE _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yp7 _ _ sys(Yfi _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtE,_)=(None,_),B:evaluate(Yp7,_)=(None,_) |- _=>destruct(Ycv5 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);pose proof(Ycyk _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(Ycyj _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtE,s)=(None,?allocated),Clear:evaluate(Yp7,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(YcvF allocated t bo(proj1(YQ _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7A;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:Ysf t bs).
{ apply(YcnB s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qavc.
Module Qavd.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QfA Qaz Qavc.
Theorem YeHC input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya sys(strlit "target")target ->exists b hdr bo arr pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start YaV b/\reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\YKJ b hdr bo/\w2n bo+88<=w2n arr/\Yof b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\Ysf b bs/\YTN b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved Target;destruct(YeHB input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&bo&hp&fp&sp&pl&rows&n&bs&Earlier&At&From&Bo&Low&Room&P&O&Tab&Below&W&Zero&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YKJ s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:Yof s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YcxV s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(YcxX u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(Yn _ _ _ _ _ _ First Second)as Both.
destruct(YcxY v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(Yn _ _ _ _ _ _ Both Third)as ReachB.
destruct(Ycyi _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(Ycyb s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:Ysf b bs).
{ apply(YcnB s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(Ycxa s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>pose proof(YcvE _ _ hdr bo Mb A Kept H)as Layout;pose proof(Ycxb _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(Ycym _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder&lo&Limit&Pt&Bt&Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YTN ?st _=>set(post:=st)in*end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(Ycyb b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:Ysf post bs)by(apply(YcnB b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qavd.
Module Qave.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qahn Qii Qrh Qa4 Qcz Qgc Qgn Qae Qad QiQ Qcy Qag ProtectedGlobal QU Qai Qaj Qav Qac Qaa QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qavd Qlg Qb2 QeR Qan.
Theorem YeHD input ctxt s0 k b sys p s pl target lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->Ya sys(strlit "target")target ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached body sys p s ->exists nib,FLOOKUP(globals s)YaH=Some(ValWord nib) /\
w2n nib+64<=w2n target/\w2n YG<=w2n target/\w2n target+16<=w2n pl.
Proof.
intros D start Beacon Local Root T Cut U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YeHC input ctxt s0 k sys lower target D Root Cut U P T)as(b' &hdr&bo&arr&pl' &rows&n&bs&Earlier&Visit&_&_&_&_& (Pl&_) &_).
assert(b'=b)by(exact(YfH start b' b(proj1 M)Visit Beacon));subst b'.
unfold Ya in Pl;rewrite Local in Pl;injection Pl as<-.
destruct(Y4P start sys target M(Yae _ _ _ D)Root T)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YP _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yh)by(rewrite<-(Ylt _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)),
(proj2(Yal _ _(proj1 nibble_key_checked)YC1 post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.
End Qave.
Module Q7d.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD Qbs QnF Qarc Qk4 QbA QbP.
Import alignment.
Import Qib QmQ Qdh Qd8 Qep Qaz Qan.
Theorem YeHE input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)first/\
Yl first=Yl b/\(first=sys \/Y2L YkW b YoZ first sys) /\
YFw first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\
YHA first bs pl rows n bo arr/\
exists hp directory parts buf,YcM first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
Ywb directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp/\
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
Y2R first hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\
Ycx parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\
Ycx parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\
Ycx parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52/\
forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Ycx parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(YczG input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(YmG input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(YczP b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp&key&log&owner&tab&_&_&_&_&_&_&_&After&_).
pose proof(Ye6i first bs pl rows n bo arr ltac:(lia)ltac:(lia)Builder Prepared)as Indexed.
destruct(YeCA first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front&directory&last&buf&Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
exists front,directory,(Q44.Y5p directory last front),buf;exact Catalog.
Qed.
End Q7d.
Module QZF.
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
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 Qd8 QmQ Qib Qbs QaW Qep QkB Qdh Qev Qcm QnF Qk4 Qaq QeS Qae QaH Qan Qa3 QaP Qk2 Qbd Qd7 QaD Qf0 QY QZ Qa6.
Lemma YeHF {F}(s:state 64 F)bs rows members spec:List.Forall2(YaR s bs)rows members ->List.In spec rows ->exists r,List.In r members/\YaR s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item&I&R);exists item;split;[now right|exact R].
Qed.
Theorem YeHG {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp:Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yo s hp ->w2n YG<=w2n bs ->
(forall b k,journal_output_regions(YE bs)log bo arr b k ->YV b k bs 80) ->exists tab,Yyb s hp bs tab(journal_output_regions(YE bs)log bo arr).
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&B&_&Bl&Tr&Unique&Gr&Bounds)Hp Floor Sep.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YeHF s bs _ _ YaF Bl(ltac:(apply in_or_app;right;now left)))as(r&In&Slot&Width&Stride).
change(Yau r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(Ready&Apart).
assert(Shape:r=Ymt(Yx r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YZ r(Yx r)88)by(left;auto).
pose proof(proj2(Yde s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yx r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yx r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YV in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YG)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yx r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Ycn8 s hp(Yx r)(table_arrays_at r)).
- now rewrite<-Shape.
- rewrite<-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.
End QZF.
Module Qavf.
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
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 Qd8 QmQ Qib Qbs QaW Qep QkB Qdh Qev Qcm QnF Qk4 Qaq QeS Qae.
Theorem YeHH {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf parts records zones:Yo s hp ->YlB s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)parts records zones ->YqP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones ->Y2R s hp bs parts records zones.
Proof.
intros Hp(old&fresh&B&T&G&Sep)Index.
destruct(Index hp old fresh Hp B T G)as(r&Key&_&_&Ready&_&_&Safe).
split.
- intros items Bind All.
assert(E:items=old).
{ apply(YuK s hp hp bs _ items old Bind B All).
intros x In;exact(proj1(proj1 G x(in_or_app _ _ _(or_introl In)))). }
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
- intros q K Q;rewrite Key in K;injection K as Eq.
assert(r=q)by(exact(Ya8 s hp hp r q(YaQ s hp r Ready)
(YaQ s hp q Q)Eq));now subst.
Qed.
Theorem YeHI {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YeCQ s pl rows n bs ->(exists idx,YFw s bo arr idx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n arr+128 ->YbR s bo arr pl rows n bs cell.
Proof.
intros(hp&old&fresh&H&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&G&Bounds)
(top&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Payload Journal Log Buf Al Lo End Before KeyEnd.
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H in H';injection H' as<-.
destruct(Ix hp old fresh H Bl Tr G)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+split.
*intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(Q&Sep).
split;[exact Q|intros b k p m R S;exact(Sep b k p m(or_introl R)S)].
*intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+split;[rewrite map_app in Unique;exact(NoDup_app_remove_r _ _ Unique)|split;[intros b k R;exact(Bounds b k(or_introl R))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer&In&Segment)]]Piece.
*exact(Apart b len p bytes(or_introl Prefix)Piece).
*pose proof(proj2(Yde s hp r p bytes Ready Piece));right;lia.
*apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+exact(YeHH s hp bs pl rows n bo arr tx log buf parts records zones H Snap Ix).
+destruct Regions as(B&_&Cell&K&S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj B(conj Cell(conj K S))))))).
Qed.
End Qavf.
Module QfJ.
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
Definition YgR(pl bo a:word 64):Prop:=List.In a[(pl+n2w 48)%w;(pl+n2w 56)%w;(bo+n2w 56)%w;(bo+n2w 64)%w].
Lemma YAT bs pl rows n log bo arr builder tx a:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->YgR pl bo a ->exists b len,Ybq bs pl rows n log bo arr builder tx b len/\YB b len a.
Proof.
intros P B[<-|[<-|[<-|[<-|[]]]]].
all:first[exists pl,64;split;[right;left;auto|unfold YB;rewrite Yq by lia;lia]
|exists bo,72;split;[right;right;right;left;left;right;left;auto|unfold YB;rewrite Yq by lia;lia]].
Qed.
Lemma YeHJ {F}(s t:state 64 F)bs pl rows n log bo arr builder tx:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->
(forall b len a,Ybq bs pl rows n log bo arr builder tx b len ->YB b len a ->memory t a=memory s a) ->forall a,YgR pl bo a ->memory t a=memory s a.
Proof.
intros P B Keep a Cell;destruct(YAT bs pl rows n log bo arr builder tx a P B Cell)as(b&len&R&Own).
exact(Keep b len a R Own).
Qed.
End QfJ.
Module Qavg.
Import Base Classical.
Import words.
Import QfJ QZ.
Open Scope N_scope.
Lemma YeHK(pl bs scratch bo:word 64):w2n pl+64<=w2n bs ->w2n bs<=w2n scratch ->w2n scratch+52<=w2n bo ->w2n bo+72<=dimword 64 ->forall a,YgR pl bo a ->w2n pl<=w2n a/\ (w2n a+8<=w2n scratch \/w2n scratch+52<=w2n a).
Proof.
intros P B S E a[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
Qed.
End Qavg.
Module QH4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFd Qez QsO QsG Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz QAD Qeb QDk QiQ Qcy QaV Qac Qbm QgG QaZ QuU QbT Qaj Qan Qcz QCn Qog Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qbq Qcm Qbs Qaq QCi.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya1 s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (QCi.YHl bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeHL {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall b len a,Ydo(Ybq bs pl rows count log bo arr builder tx)tx b len ->YB b len a ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y64 block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeG4 x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaD(YdZ 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmT opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4s _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Ypq _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaD(Y64 true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(YjL _ _ _ _ Returned))as Before.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeHM input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall b len a,Ydo(Ybq bs pl rows count log bo arr builder tx)tx b len ->YB b len a ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(YeHL s t addr rv observe Preserve(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd7h input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,Yen en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yu2 en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeF6 input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeF9 input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QH4.
Module QH5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCi Qtx Qqq Qfc QD1 Qav QbJ QFd Qez QsO QsG Qbo Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz QAD Qeb QDk Qcy QaV Qac Qbm QgG QuU QbT Qaj Qan Qcz QCn Qog Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qbq Qcm Qbs Qaq QH4.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya1 s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHl bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeHN input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall base len a,Ydo(Ybq bs pl rows count log bo arr builder tx)tx base len ->YB base len a ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached(Yi guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yv1 in Run,Site,Witness.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeHM bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out Ygj b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yae _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeFj start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_&_&_&_&_&_&Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R[Low HighWord];destruct(Range _ _ R)as(Bottom&_&Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ActiveAccountLookup.
End QH5.
Module QHA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG7 QE9 Qvj Qep Qhz Qb7 Qa7 Qbi Qbv Qag Qsh QrH QAR Qkh QaT QCi Qtx Qqq Qfc QD1 Qav QFd Qez QsO QsG Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz QAD Qeb QDk Qcy QaV Qac Qbm QgG QuU QbT Qaj Qan Qcz QCn Qog Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qbs Qaq QH5 Qob.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya1 s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHl bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrY:= (Yi guestFn_get_code).
Theorem YeHO input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YrY s ->active_catalog s ->evaluate(YrY,s)=(Some(panSem.Return rv),t) ->active_catalog t/\
(forall base len a,Ybq bs pl rows count log bo arr builder tx base len ->YB base len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a).
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo7 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yvg input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YeDv s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_).
split.
2:{ intros base len a Region Own Apart;exact(YdbH s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia)ltac:(lia)Run base len Region Own Apart). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycx parts records zones b n ->Ycx more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YRK in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YeHP input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall base len a,Ybq bs pl rows count log bo arr builder tx base len ->YB base len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached(Yi guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeHN bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P(fun x y Keep=>Preserve x y(fun base len a R W _=>Keep base len a(or_introl R)W)) (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeHO input ctxt s0 k out code_entry post v D Out(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End QHA.
Module Qavh.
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
Import QnD Qob QCi Qca Qez Qb1 Qar Qahn QGu QiH Qc2 Qwr Qfc Qauz Qav0 QaZ Qan QbT QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qav QrH Qa6 Qa7 Qcy Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Import Qave QfJ Qavg QHA Qcq QeR Qbs Qaq Qcm Qaz Qbv Qae QZ Qb2 Qgn Qgc Qcz QaM.
Theorem YeHQ input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->YbR sys bo arr pl rows n bs cell ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,YgR pl bo a ->memory last a=memory en a.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeHD input ctxt s0 k b sys ext_body en pl target lower D Beacon Local Root T Time U P Visit)as(nib0&N0&Nlow&Sponge&PlLow).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeHK pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)a Field)as(Above&Apart).
destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base&len&R&W).
refine(proj2(YeHP bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
destruct(YeHD input ctxt s0 k b sys _ v pl target lower D Beacon Local Root T Time U P AtW)as(nib&Nib&NibLow&Sp&_).
pose proof(Yn _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YB in W;lia).
refine(eq_trans _ Seen).
apply(YjW v z a ret(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End Qavh.
Module Qavi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qob QCi Qez Qb1 Qar QB1 Q6s Qga Qjz QMr Qnm QiH Qap QaH Qbl QbT Qan Qaz QY Qac QaB Qai QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QTi QavG QFo QacU QtD QZ QlP Qky Qi0 QBc Qcc Qag Qc0 Qa6 Qcm Qbf Qgr Qb3 Qaq Qbq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation ext:= (Yi guestFn_ext_code_of).
Import QavH Qavh QfJ Qb2 Qca.
Theorem YeHR input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yj s msg 24=Word target ->YbR sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->exists post last YIG,reached YaI s Ywu post/\
evaluate(Ywu,post)=(Ydy raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(Yan post msg 152 first/\Ydf post child msg) /\
YaT post bs tx msg fence first owns/\
forall a,YgR pl bo a ->memory post a=memory s a.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycg s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YEq raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YEL s msg bs Inputs)Run)as(call&end_&recipient&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
rewrite TargetWord in Word;injection Word as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Ywu,call)=(Ydy raised rv,end_))in R.
destruct(YEN raised YaI s call end_ _ _ _ _ _ _ _ target rv(proj1 Mc) (YhT(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaT ent bs tx msg fence first owns).
{ change(YaT(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxw bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(base&len&Region&W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:Ygd ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YAk s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeGd input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaT post bs tx msg fence first owns).
{ change(YaT(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yoe post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YAk ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Handles:Yan post msg 152 first/\Ydf post child msg).
{ assert(Observed:forall a,Ykz s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
-
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yal _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yts child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros a FieldA.
pose proof(Yoe ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(YRJ ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Before)as Scans.
pose proof(YeHQ input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys(Yn _ _ _ _ _ _ Dispatch Visit)TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia)U P Call Cut a FieldA)as Saved.
change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite Saved.
change(memory(Yl ent)a=memory s a);now rewrite En,Same.
Qed.
End Qavi.
Module Qavj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QavH Qez Qb1 Qar Qtx QtD QaH QZ Qky Qap Qbl QbP QKN Q9b QWJ QacH QacB Qac1 QbF Qjz Qac6 Qt4 Qbb Qac Qaa QJ Qaf QQ QG QN QT QavL Qc0 Qb3 QaA QY Qae Qad QQw Qbf QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QacW Qap QaF QQ QG Qai QaV Qbs Qbo Qae Qad.
Import Parameters.
Import Qbr Qe9 QacC QbY Qga QZ8.
Theorem YeHS {F}(start en s t:state 64 F)lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(protect:word 64->Prop):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaI en ->reached YaI en Ywu s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YF en child ->YdT child ->YH child ->Yj en child 112=Word msg ->Ya s(strlit "msg")msg ->Yan s msg 152 first ->Ydf s child msg ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT s bs tx msg fence first owns ->evaluate(Ywu,s)=(Ydy raised rv,t) ->lower<=clock t ->
(forall copied last key stop,reached YaI en Ykt copied ->evaluate(Ykt,copied)=(None,last) ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YaT copied bs tx msg fence first(Yah owns key stop) ->Ya1 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan copied msg 152 first ->Ydf copied child msg ->forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory copied a) ->forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros M0 Base Root Site U P Ev Cells Fr Link Msg First Handle G C Warm Run Time Rest a Protected Low.
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Site))as M.
change(evaluate(Yd4B,s)=(Ydy raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd4B s Yfl gate/\
Ya gate(strlit "msg")msg/\Yl gate=Yl s/\
evaluate(Yfl,gate)=(Ydy raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply Yd8E|eapply YJQ];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya1(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YAk s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydf gate child msg).
{ change(Ydf(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaT gate bs tx msg fence first owns)by(change(YaT(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(Older:memory gate a=memory s a)by(change(memory(Yl gate)a=memory s a);now rewrite Frame).
pose proof WarmGate as(h0&os&fs&ws&H0&A0&Max&BsEnd&TxEnd&Gap0&MsgEnd&FEnd&_).
assert(EndTime:lower<=clock ended).
{ pose proof(YaO _ _ _ _ Here)as T;rewrite Run,Eval in T;cbn[snd]in T;lia. }
assert(Final:forall arm,reached Yfl gate YfD arm ->evaluate(YfD,arm)=(Some(panSem.Return rv),ended) ->memory ended a=memory arm a).
{ intros arm FinalAt FinalRun.
change(w2n h0<=scratchStart)in Max.
refine(YSe start en arm ended lower child msg rv a M0 Base U P Root Ev Cells Fr Link(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Here FinalAt))ltac:(lia)_ _ FinalRun EndTime);intros Eq;subst a;rewrite Yq in Low by(pose proof(w2n_lt h0);lia);lia. }
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory ended a=memory s a).
destruct(YHv gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ subst raised;destruct Skip as(Next&Finish);rewrite(Final gate Next Finish);exact Older. }
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQw.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeFi gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(head0&os1&fs1&ws1&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKL gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(CopyFrame:memory copied a=memory gate a).
{ unfold Yo in H0,Ptr;rewrite H0 in Ptr;injection Ptr as<-;apply Keep;left;lia. }
assert(Write:memory last a=memory gate a).
{ destruct raised.
- change(evaluate(Ykt,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd8o copied last rv(proj1(path_mapped _ _ _ _ Mg At))Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory;now rewrite Memory.
- rewrite(Rest copied last hp stop(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Here At))Tail Key Al Room New Gc Cc FirstCopied WarmHandle a Protected Low);exact CopyFrame. }
assert(Arm:memory arm a=memory gate a)by(change(memory(Yl arm)a=memory gate a);now rewrite End).
unfold Yd8k in Back;destruct raised;[subst arm|destruct Back as(Next&Finish);rewrite(Final arm Next Finish)];now rewrite Arm.
Qed.
End Qavj.
Module Qavk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QFo.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YeHT ceiling(s t:state 64 F)addr:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->CBefore ceiling t/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybn s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YeFx ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yx item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem YeHU ceiling(s t:state 64 F)addr ret:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YeFx ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaF(Yx item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qavk.
Module Qavl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QFo QaA Qar Qeb Qaz QDk Qcy QiQ QaB QaV Qac QaZ QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import QavA Qavk Qaq.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YeHV ceiling(s t:state 64 F)addr rv base len a:owns base len ->YB base len a ->mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->CBefore ceiling last/\memory last a=memory en a) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t/\memory t a=memory s a.
Proof.
intros Owned Cell M Cat Q Addr Witness Run.
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u/\memory u a=memory s a)_ _ _ s t addr rv M(conj Cat eq_refl)Q Addr _ Run).
- intros u v Frame[Cu Word];split;[exact(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
change(memory(Yl v)a=memory s a);now rewrite Frame.
- intros u v key Mu[Cu Word]Query Key Mark.
destruct(YeHT bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv&Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v key r Mu[Cu Word]Query Key Mark.
destruct(YeHU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv&Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v r Here[Cu Word]End Time;destruct(Witness u v r Here Cu End Time)as(Cv&Keep);exact(conj Cv(eq_trans Keep Word)).
Qed.
End OwnedAccountLookup.
End Qavl.
Module Qavm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QavA QavB QaA QacU QQD Qez QsO QsG Qd8 QdW Qdh Qar Qb1 Qig Qfd Qaz Qcy QuU QbT Qaj Qan Qcz Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qb2 Qavl Qave Qgc Qgn QaM Qae Qbs Qaq Qcm QaZ.
Theorem YeHW input ctxt s0 k b out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YB base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(YeHV bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yoe en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(YaE _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
destruct(YeHD input ctxt s0 k b sys _ en pl target lower D Beacon Pl Sys Target Tsys U P AtW)as(nib0&N0&Nlow&Sponge&PlLow).
pose proof Warm as(h0&os&fs&ws&Hp&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Owned)as(_&_&Top).
apply(YjW en last a v(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Visit));[|exact End].
exact(initialized_witness_word input ctxt s0 k en last h0 nib0 a lower v D Visit Hp Hi ltac:(destruct Word;lia)N0 ltac:(lia)ltac:(lia)U P End Ct'). }
split.
- exact(Yd8Z input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeGX input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qavm.
Module Qavn.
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
Import QavC QFo Qtx Qqq Qfc QD1 Qav Qez QaA QAI Qbo QacU Qar Qb1 Qaz QbT Qaj Qan QbJ Qac QgG Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qavm Qad Qae Qb2 Qbs Qaq Qcm.
Theorem YeHX input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YB base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yi guestFn_get_account)s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yv1 in Run,Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\memory z a=memory s a).
{ apply(YeHW input ctxt s0 k b0 out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a
Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\memory mid a=memory b a ->Catalog t/\memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(Yl t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yoe b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ pose proof Warm as(h0&os&fs&ws&Hp0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as<-.
destruct(Bounds base len Owned)as(_&_&Limit);apply Keep;destruct Word;lia. }
split.
- exact(YHE b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeFi b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem YeHY input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YB base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yi guestFn_get_account)s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned _ Word Low.
exact(YeHX input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low).
Qed.
End Qavn.
Module Qavo.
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
Import QavD QFo QavF QtD QTi Qez QaA Qa6 QZC Qga QacU Qar Qaz QbT Qaj Qan Qfc QgG Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Import Qavn QE9 Qob QrH Qbv Qb2 Qbs Qaq Qcm.
Theorem YeHZ input ctxt s0 k b0 out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YB base len a0 ->w2n pl<=w2n a0 ->
(w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0) ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Beacon Pl Target Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\memory mid a0=memory s a0).
{ apply(YeHY input ctxt s0 k b0 out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0
Cover CellFit BufFit ltac:(lia)D Beacon Pl Target Owned Region Word Low Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yoe code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo7 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yvg input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(YdbH code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk ltac:(lia)ltac:(lia)CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Result.
change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qavo.
Module Qavp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacA QavI QavK QtD Qtx QaA Qc0 QacU Qar Qap QaH QWJ Qt4 Qez Qae Qb3 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Parameters.
Import QavL Qac9 QaY Qac7 QZ.
Theorem YeHa {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns(observe:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaT copied bs tx msg fence first owns ->Ygd copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->
(forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
Ygd warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
forall b len a,observe b len ->YB b len a ->memory warmed a=memory copied a.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Ranges Run.
set(W:=fun s:state 64 F=>forall b len a,observe b len ->YB b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd8L fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Yoe copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(Yd8h copied last child first key bs tx msg fence first owns(fun s=>Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)
(fun s=>Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte;split;[|intros b len a Seen Cell;now rewrite Mem].
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
exact(proj2(YeFi copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge[Before Saved];split;[|intros b len a Seen Cell;rewrite(FeeKeep s t fee Ms Es Charge a ltac:(pose proof(Ranges b len Seen);destruct Cell;lia));apply Saved with b len;assumption].
pose proof(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(YeGf s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write[Before Saved];split.
2:{ intros b len a Seen Cell;specialize(Ranges b len Seen)as(L&Size&Below&Limit).
pose proof Tables as(hp&old1&fresh1&warm1&Ptr&_).
rewrite(Yd8g s t child first key bs tx msg fence first owns hp b len Ms Name Es Ss Field Tables Ptr L Size Below Write a Cell);exact(Saved b len a Seen Cell). }
exact(proj2(YeGi s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qavp.
Module Qavq.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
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
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH QacA Qac1 QacH QZC QTi QCP Qar Qbl Qt4 QbY Qavo Qavp QtD QFo QaF Qga Qky QacW Qb2 Qbs Qap QacE QY.
Theorem YeHb input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:let owns:=Yah parent key stop in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Ykt copied ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YF dispatch child ->YdT child ->YH child ->Yj dispatch child 112=Word msg ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yan copied msg 152 first ->Ydf copied child msg ->YaT copied bs tx msg fence first owns ->Ygd copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->YB base len a ->w2n pl<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->88<=w2n a ->w2n a+8<=w2n msg ->evaluate(Ykt,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab&Ec&Wc&Fd);rewrite(proj2 First)in Fd;injection Fd as<-.
assert(Slot:Yan copied child 168 first)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof Group as(h&old&fresh&warm&Hp&_&Max&BsEnd&TxEnd&GapF&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall(b:word 64)len,b=n2w 88/\len=w2n msg-88 ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart).
{ intros b len0[-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n YG)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(YrX key stop parent Al Gap)]).
destruct(YeHa copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _(fun b len Own=>or_introl(Cover b len Own))Mc Fr K Ec Slot First Group Catalog(proj1 Query)(proj2 Query)Obs Run)as(warmed&fin&Warm&TailRun&Back&Kw&Gw&Cw&WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(Yn _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last0&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(YOD:=ex)in*end.
assert(Tm:lower<=clock ef).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)YOD)by(exact(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed YOD eq_refl(conj Gw Cw))).
pose proof(YeHZ input ctxt s0 k b0 out sys dispatch YOD ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)target base len a(fun b len Own=>or_introl(Cover b len Own))Cell Buf Early Arr Order D Beacon Pl Target(or_introl(Cover base len(or_introl(or_introl Region))))Region Word Above Apart Out Sys Scope(Yn _ _ _ _ _ _ At Entry)Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in*end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a(memory post_state a)Me Ev Cells Link _ _ post_state _ last0(Yn _ _ _ _ _ _ At Resume)eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(Yl last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep(n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qavq.
Module Qavr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qob QCi Qez Qb1 Qar QB1 Q6s Qga Qjz QMr Qnm QiH Qap QaH Qbl QbT Qan Qaz QY Qac QaB Qai QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QTi QavG QFo QacU QtD QZ QlP Qky Qi0 QBc Qcc Qag Qc0 Qa6 Qcm Qbf Qgr Qb3 Qaq Qbq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation ext:= (Yi guestFn_ext_code_of).
Import QavH Qavh QfJ Qb2 Qca.
Import Qavi Qavj Qavq Qavg Qob QrH QaF QbY Qav.
Theorem YeHc input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yj s msg 24=Word target ->YbR sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->forall a,YgR pl bo a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time a Field Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Ms);apply(Ycg s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YeHR input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)as(post&last&val&Next&Tail&End&Msg&Code&Gr&Cat& (Slot&Wh) &Ready&Prefix).
pose proof(YaO _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(Yl t)a=memory s a);rewrite End;change(memory last a=memory s a).
rewrite<-(Prefix a Field).
refine(YeHS start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(YgR pl bo)M(Yae _ _ _ D)Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia)_ a Field Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L.
pose proof Prior as((Bs&PlLow&PlEnd&_) & (index&previous_heap&key0&j&owner&tab&_&Key0&_&_&_&LogStart&LogEnd&BoEnd&_) &_&_).
destruct(Yo7 input ctxt s0 k out _ sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key0;injection Key0 as<-.
pose proof(Yvg input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeHK pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)x F)as(Above&Apart).
destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)F)as(base&len&R&W).
exact(YeHb input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len x
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W Above Apart ltac:(lia)L Copy).
Qed.
End Qavr.
Module Qavs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVF Qcf QgE Qdj Qg2 Qw3 Qb4 QaN QZ QaB Qbo Qae Qad Qbf Qe9 QaK Qav QN QT Qaf QJ QQ QG Qah Qac Qbg QSV Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YeHd input ctxt s0 k lower s u hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkG "frame_start")Yce u prepared s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->globals u=globals s/\table_heap_frame s u hp hp.
Proof.
intros D start U P Site Time Path Ptr Align High.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybda start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd9u input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMT en s(YP _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfJ _ _ _ _ _ Path)as(last&E&Data).
destruct(YUq s last rec(YP _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
pose proof(YSF _ _ _ _ _ Path _ _(reached_root prepared s))as Visits.
split;[exact Gl|constructor].
- exact Ptr.
- unfold Yo;now rewrite Gl.
- exact Align.
- exact(conj(N.le_refl _)High).
- now rewrite Gl.
- now rewrite Gl.
- exact(YbD _ _ _ _ Visits).
- exact(Qbg.reached_byte_order _ _ _ _ Visits).
- intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in High;lia.
Qed.
End Qavs.
Module Qavt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavs Qb4 QaN QaB Qauv Qc0 QbP QtD QaA Qb1 Qar QacU Qbo Qae Qe9 QaK Qaj Qab QN QT Qaf QJ QQ QG Qac Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YeHe input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkG "frame_start")Yce u prepared s ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->globals u=globals s/\
YaT u bs tx msg fence first owns/\
Ygd u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeHd input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl&Frame).
split;[exact Gl|].
exact(YeFs s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(Yag false))Gl)).
Qed.
End Qavt.
Module Qavu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYU Qavt QFP Qiz Qeg QaA Qc0 Q5P QFo QtD Qar Qap QbG QaF Qb4 Qai Qah Qac QaK QaJ Qaa Qaj Qab QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YeHf input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists head last out,reached Yce s driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
(YjR s child ->YaT head bs tx msg fence first owns/\
Ygd head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P Site Time Ev Cover Group Catalog Run.
pose proof(YAY s bs tx msg fence first owns _ Cover Group)as Narrow.
destruct(YdAJ input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site Time Ev Narrow Run)as(en&mid&rv&head&last&out&Entry&In&Init&Head&Framed&Drive&End&Tables).
exists head,last,out;split;[exact Head|split;[exact Drive|split;[exact End|]]].
intro Quiet.
destruct(YWD input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Entry))as Me.
pose proof(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_start)en(strlit "evm_empty")D(Yn _ _ _ _ _ _ Site Entry)ltac:(cbn;auto))as Empty.
assert(Ev':YF en child)by(change(YF(Yl en)child);now rewrite In).
assert(Cur':FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yl en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(Quiet':YjR en child)by(change(YjR(Yl en)child);now rewrite In).
assert(Group':YaT en bs tx msg fence first owns).
{ change(YaT(Yl en)bs tx msg fence first owns);now rewrite In. }
pose proof(YAk s en bs pl rows n bo arr tx log buf cell directory floor _ In Catalog)as Before.
pose proof(YeFt en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover
Me Empty Ev' Cur' Fr Floor Gap Quiet' Group' Before Init)as After.
exact(@YEm _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)mid head Framed After).
Qed.
End Qavu.
Module Qavv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVF Qcf QgE Qdj Qg2 Qw3 Qb4 QaN QZ QaB Qbo Qae Qad Qbf Qe9 QaK Qav QN QT Qaf QJ QQ QG Qah Qac Qbg QSV Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YeHg input ctxt s0 k lower s u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkG "frame_start")Yce u prepared s ->globals u=globals s/\forall a,w2n a<scratchStart ->memory u a=memory s a.
Proof.
intros D start U P Site Time Path.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybda start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd9u input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMT en s(YP _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfJ _ _ _ _ _ Path)as(last&E&Data).
destruct(YUq s last rec(YP _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
split;[exact Gl|];intros a Low;rewrite<-Mt;apply Keep;intro Eq;subst a;rewrite Yq in Low by lia;lia.
Qed.
End Qavv.
Module Qavw.
Import QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz QKN Q9b Qky.
Import QVF QjF QbD Qgx Qiz Qeg Qbm Qb4 QaK QzM Qgp QbG Qa6 QaF Qap QZ QlP Qd2.
Theorem YeHh input ctxt s0 k lower s t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Yce s(Yi guestFn_frame_start)en/\Yl en=Yl s/\
evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Yce s driver head/\Yl head=Yl mid/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
(YjR s child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P Site Time Ev Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YWD input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaD start_call YuM s t _ eq_refl Run)as(next&Call&Tail).
destruct(Yc5 s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Yce s(Yi guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Yce s YuM next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Yc5 next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yh(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yl t=Yl back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet a Low;change(memory(Yl head)a=memory s a);change(Yl head)with(Yl next);rewrite End.
assert(Empty:Ybh en)by(exact(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_start)en(strlit "evm_empty")D(Yn _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
apply(proj2(YdAH en mid child rec rv Ms Empty Ev Cur Fr Gap Quiet Body));split.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I.
destruct(Yts child Fr)as(High&Base);change scratchEnd with 2965299200 in High.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qavw.
Module Qavx.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavu Qavt Qeg QtD QaA Qc0 Qar Qap QaF Qai Qb4 QaN QjF Qaa Qac Qah QaV QaK QaB QaJ QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qavv Qavw.
Theorem YeHi input ctxt s0 k lower s t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch head last out,caller_path(YkG "frame_start")Yce launch prepared s/\
reached prepared s Yce launch/\reached Yce launch driver head/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
(YjR launch child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev Run.
destruct(YgK _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(YjU _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaO _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeHg input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names&Keep).
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
destruct(YeHh input ctxt s0 k lower launch launched child D U P(Yn _ _ _ _ _ _ At Visit)ltac:(lia)Active Actual)as(en&mid&rv&head&last&out&Entry&In&Init&Head&From&Drive&End&Saved).
exists launch,head,last,out;split;[exact Path|split;[exact Visit|split;[exact Head|split;[exact Drive|split;[exact(eq_trans Frame End)|]]]]].
intros Q a Bound;exact(eq_trans(Saved Q a Bound)(Keep a Bound)).
Qed.
End Qavx.
Module Qavy.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM Q0w QNd QbY Qw3 Qai Qc8 Qgx Qeg Qake QgE Qcf Qb4 QaN QaB Qap QZ Qbl Qa8 Qf9 Qjc Q8u.
Import Parameters.
Lemma YeHj {F}(post launch:state 64 F)child rec msg target:code post=Yh ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->caller_path(YkG "frame_start")Yce launch prepared post ->Yj post child 112=panSem.Word msg ->Yj post msg 136=panSem.Word(n2w 0) ->
(Yj post msg 168=panSem.Word(n2w 1) \/(Yj post msg 104=panSem.Word target/\ (memory launch target=memory post target ->YQ0 launch target))) ->YjR launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices.
destruct(YfJ _ _ _ _ _ Path)as(z&Prefix&Data);destruct(YUq _ _ _ C Cur Prefix)as(_&Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->Yj launch msg i=Yj post msg i).
{ intros i I;unfold Yj;apply Heap;rewrite Yq by lia;lia. }
assert(L:Yj launch child 112=panSem.Word msg).
{ unfold Yj;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia]. }
destruct Choices as[Dis|(Code&Test)].
- destruct(Yj launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End Qavy.
Module Qavz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qav7 Qav9 QavH Qca Qez Qb1 Qar QB1 Qe2 Qe9 Qga Qjz QD9 Qacf Qace QaiU QY Qbl QbY QbN Qbr QaK Qa6 QbT Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavP QavQ QavR QavV QaF Qav Qbf QQw QaA Qc0 QbF QFo Q5P QavM QtD QaH Qky Qyp Qi0 QlP QZ Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qav8.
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
Import Qauy Qc0 QbF Qav2 QYi Qca Qez QaA Qb1 Qar Qo9 QJ6 Qmi QB1 Qa6 QxS QbN Qdm Qbr QaK QiV Qe6 QcH Qfc Qbc Qan QbT Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qav QY Qbo QZ QbB QaV QtD QaH Qr7.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Theorem YeHk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ycj process/\
evaluate(Ycj,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfb before/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yg1 process msg te/\
Yak bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfZ process msg bs/\
Ygd process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaT process bs tx msg fence first owns/\
Publish tx log buf directory msg fence first floor packet stop mid returned) ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys Yfb before/\Ya before(strlit "out")packet/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj after msg 24=Word target/\memory after target=memory sys target/\
system_builder_geometry sys bs tx arr buf floor/\
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(exists mid returned,Yl mid=Yl tailfin/\Yl before=Yl returned/\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
(YBS false after after tailfin(ValWord child) /\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
Ygd launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/exists raised dispatch ended val finish post end_ YIG,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached Yay after YaI dispatch/\
Ygd dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan dispatch msg 152 first/\
reached YaI dispatch Ywu post/\
evaluate(Ywu,post)=(Ydy raised val,end_) /\
Yl ended=Yl end_/\Yl finish=Yl ended/\
YBS raised after finish tailfin(ValWord child) /\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\
Ydf post child msg/\
YaT post bs tx msg fence first owns/\
YeGk post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns/\
(raised=false ->YaT finish bs tx msg fence first owns/\
Ygd finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
Ygd launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->YaT tailfin bs tx msg fence first owns/\
Ygd tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycj process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeGT input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target/\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr&Low&High&To&_);rewrite TargetAtChild in To;injection To as<-;auto. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop;split;[exact JournalName|].
split;[exact(Yn _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(YeGU after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(YeGq after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)as(launch&AtLaunch&LaunchRun&ActiveChild&Tables&Bound&Memory).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&Flag&_).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]].
split.
- unfold dispatch_startup_fields,Yj in*;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaO _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaO _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Yge dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaO _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yug start after depth dispatch lower child _ M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Yts child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
destruct(YeGe input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)as(post&end_&YIG&Post&Continue&Return&Message&Code&New&NewCatalog&FirstPost&HandlePost&WarmPost).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Dispatch Post))as MapPost.
pose proof(YeGl post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->YaT finish bs tx msg fence first owns/\
Ygd finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
Ygd launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(YeGp input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables&Final).
assert(TablesFinish:YaT finish bs tx msg fence first owns).
{ change(YaT(Yl finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(YAk ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yl finish));rewrite End;exact(YQ _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain&_&Byte&_).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yl finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbD _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yl finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QQw.reached_byte_order _ _ _ _ Dispatch). }
destruct(YeGq after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)as(launch&AtLaunch&LaunchRun&ActiveChild&LaunchTables&LaunchCatalog&Memory).
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YAY dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yan dispatch child 112 msg).
{ split;[exact(Ycg dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd9t input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)as(ChildPtr&Transfer&CodeField).
assert(SameOperand:Yj dispatch msg 104=Yj after msg 24).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&_).
unfold Yj in*.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr&_&_&_&_&_&Flag&_).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite<-SameOperand]]. }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]].
split.
- unfold dispatch_startup_fields,Yj in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yj dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(Ydbe input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yj in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->YaT tailfin bs tx msg fence first owns/\
Ygd tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intro Exn;subst raised.
destruct(YeGr post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as(Tables&Bound).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler&done_&H&HandlerFrame&Handler&EndTail&Names&Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaT handler bs tx msg fence first owns).
{ change(YaT(Yl handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(YAk end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YF handler child)by(change(YF(Yl handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaO _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(YeGz start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first(ValWord child)owns Cover M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)as(AfterHandler&AfterCatalog).
split.
- change(YaT(Yl tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- exact(YAk done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog). }
exists raised,dispatch,ended,val,finish,post,end_,YIG;split;[exact RaisedReturn|].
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
End Qavz.
Module Qaw0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qav7 Qav9 QavH Qca Qez Qb1 Qar QB1 Qe2 Qe9 Qga Qjz QD9 Qacf Qace QaiU QY Qbl QbY QbN Qbr QaK Qa6 QbT Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavP QavQ QavR QavV QaF Qav Qbf QQw QaA Qc0 QbF QFo Q5P QavM QtD QaH Qky Qyp Qi0 QlP QZ Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import Qav8 Qavz.
Theorem YeHl input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys Yfb before/\Ya before(strlit "out")packet/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj after msg 24=Word target/\memory after target=memory sys target/\
system_builder_geometry sys bs tx arr buf floor/\
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(YBS false after after tailfin(ValWord child) /\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
Ygd launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/exists raised dispatch ended val finish post end_ YIG,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached Yay after YaI dispatch/\
Ygd dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan dispatch msg 152 first/\
reached YaI dispatch Ywu post/\
evaluate(Ywu,post)=(Ydy raised val,end_) /\
Yl ended=Yl end_/\Yl finish=Yl ended/\
YBS raised after finish tailfin(ValWord child) /\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\
Ydf post child msg/\
YaT post bs tx msg fence first owns/\
YeGk post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns/\
(raised=false ->YaT finish bs tx msg fence first owns/\
Ygd finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
Ygd launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->YaT tailfin bs tx msg fence first owns/\
Ygd tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaT mid bs tx msg fence first owns ->Ygd mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT returned bs tx msg fence first owns/\
Ygd returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
destruct(YeHk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(YeGL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result) &Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop.
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj _ Cases))))))))))))))).
intro Layout.
destruct(YEm bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables&Catalog).
exact(YEm bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
Qed.
End Qaw0.
Module Qaw1.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import QVO QbC QgP Qax Qcl QaT QG QaK QN QT QJ Qaf.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Example system_prepared_parent_ok:excludes_site(YhY YbMy(Yi4 YbMy))(fun _=>true)body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeHm {F}(sys entry ready:state 64 F):code sys=Yh ->reached body sys preparation entry ->reached body sys prepared ready ->evaluate(preparation,entry)=(None,ready).
Proof.
intros C At Next.
destruct(proj1 preparation_origins)as((D&T) &Only&_).
destruct(Yf2 YbMy _ _ D T body sys ready prepared C system_prepared_parent_ok eq_refl Next eq_refl)as(p&u&Parent&Child& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C Parent Matched)as In.
assert(G:YeY(Yi4 YbMy)body=[after_open_site]).
{ change(YeY(Yi4 YbMy)QG.entry_call=[after_open_site]);exact Only. }
rewrite G in In;destruct In as[<-|[]].
assert(H:reached body sys preparation u)by(eapply reached_child;[exact Parent|apply seq_left_run]).
assert(entry=u)by(exact(YNi sys entry u C At H));subst entry.
unfold after_open_site in Child;inversion Child;subst;assumption.
Qed.
End Qaw1.
Module Qaw2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavu Qavt Qeg QtD QaA Qc0 Qar Qap QaF Qai Qb4 QaN QjF Qaa Qac Qah QaV QaK QaB QaJ QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qavv Qavw Qavx Qavy Qiz Q4v QbN QaM Qb2 QU QlP Qap QaF QY Qav.
Theorem YeHn input ctxt s0 k b sys s t child lower msg target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys ->Yl sys=Yl b ->Ya sys(strlit "target")target ->reached(Yi guestFn_process_unchecked_system_transaction)sys prepared s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->Yj s child 112=Word msg ->Yj s msg 136=Word(n2w 0) ->
(Yj s msg 168=Word(n2w 1) \/Yj s msg 104=Word target) ->
(Yj s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->exists head last rv,reached prepared s driver head/\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\(exists u,caller_path(YkG "frame_start")Yce u prepared s/\YjR u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Beacon Enter Frame Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(Yn _ _ _ _ _ _ Beacon Enter)as Sys.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeHi input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)as(launch&head&last&rv&Path&Visit&At&Drive&End&Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(YeHg input ctxt s0 k lower s launch D Un Pn Root ltac:(lia)Path)as(Names&_).
assert(A:YF launch child)by(unfold YF;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(YaO _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(Yce,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(YWD input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia)A)as(rec&Fr&Cur&Floor&Gap).
rewrite Names in Cur.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:YjR launch child).
{ refine(YeHj s launch child rec msg target(YP _ _ C _ _ Root)Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(YdbD input ctxt s0 k sys lower target b D Beacon Enter Frame Target
ltac:(pose proof(YaE _ _ _ _ Scope);lia)U P Yce launch Lroot(eq_trans Held Saved)). }
destruct(Yts child Fr)as(H&_);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(Yn _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qaw2.
Module Qaw3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavu Qavt Qeg QtD QaA Qc0 Qar Qap QaF Qai Qb4 QaN QjF Qaa Qac Qah QaV QaK QaB QaJ QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YeHo input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch launched head last out,reached prepared s Yce launch/\
caller_path(YkG "frame_start")Yce launch prepared s/\
globals launch=globals s/\lower<=clock launch/\
evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\
Yl t=Yl last/\
reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\
YF launch child/\YaT launch bs tx msg fence first owns/\
(YjR launch child ->YaT head bs tx msg fence first owns/\
Ygd head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P At Time Ev Cover Group Catalog Run.
destruct(YgK _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(YjU _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaO _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeHe input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P At ltac:(lia)Path Cover Group Catalog)as(Names&Tables&Before).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
destruct(YeHf input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P(Yn _ _ _ _ _ _ At Visit)ltac:(lia)Active Cover Tables Before Actual)as(head&last&out&Head&Drive&End&Preserve).
exists launch,launched,head,last,out;split;[exact Visit|split;[exact Path|split;[exact Names|split;[exact LaunchTime|]]]].
exact(conj Actual(conj(eq_trans Frame End)(conj Head(conj Drive(conj Active(conj Tables Preserve)))))).
Qed.
End Qaw3.
Module Qaw4.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import QaN QJ.
Local Opaque evaluate.
Lemma YY6 {F} mark target(x y:state 64 F)p s:caller_path mark target x p s ->caller_path mark target y p s ->x=y.
Proof.
intros Path;revert y.
induction Path as[Hit|k sh e q s v Miss Arg Shape Next IH|a b s mid Miss Prefix Next IH|k sh f args q s pc ls rt v mid Miss Entry Body Binding ReturnShape Next IH];intros y Other;inversion Other;subst;try congruence.
- match goal with K:caller_path mark target y q(set_var k ?w s) |- _=>assert(w=v)by congruence;subst;exact(IH y K)end.
- match goal with K:caller_path mark target y b ?end_|- _=>assert(end_=mid)by congruence;subst;exact(IH y K)end.
- destruct Entry as(vs&Args&Lookup&Clock).
match goal with E:entry_call s f args ?pc' ?ls' ?rt' |- _=>destruct E as(vs' &Args' &Lookup' &Clock');assert(vs'=vs)by congruence;subst vs';assert(pc'=pc)by congruence;assert(ls'=ls)by congruence;subst
end.
match goal with K:caller_path mark target y q(set_var k ?w(set_locals(locals s) ?end_)) |- _=>assert(w=v)by congruence;assert(end_=mid)by congruence;subst;exact(IH y K)end.
Qed.
End Qaw4.
Module Qaw5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavu Qavt Qeg QtD QaA Qc0 Qar Qap QaF Qai Qb4 QaN QjF Qaa Qac Qah QaV QaK QaB QaJ QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qavv Qavw Qavx Qavy Qiz Q4v QbN QaM Qb2 QU QlP Qap QaF QY Qav Qaw0 Qaw1 Qaw2 QVO Qca QbT Qbr Qe9 Qacf Qace QD9 QavQ QaA Qae Qaw3 Qaw4 QZ1 QtD.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Theorem YeHp input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b body sys ->Yl sys=Yl b ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
Yl t=Yl last/\
(exists tx log buf dir floor msg fence first packet stop,let owns:=QbF.Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
YaT head bs tx msg fence first owns/\Ygd head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(YkG "frame_start")Yce u prepared ready/\YjR u child.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeHl input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Beacon Enter))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeHm sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\
YaT launch bs tx msg fence first(QbF.Yah(YS bs pl rows n bo arr tx log(Qar.BuilderKeyBuffer buf)fence first)packet stop) /\Ygd launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg/\(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YIG&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdbV sys ready launch C Scope(Yn _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as<- <-.
pose proof G as(h&os&fs&ws&_&_&Max&BsEnd&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yj ready msg 168=Word(n2w 1) \/Yj ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yj ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(YeHn input ctxt s0 k b sys ready t child lower msg target D Beacon Enter Frame Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))as(head&z&ret&Head&Drive&Back& (launch&Path&Quiet) &Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Beacon(Yn _ _ _ _ _ _ Enter Scope))as Global.
set(owns:=QbF.Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeHo input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&actual&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(launch=u)by(exact(YY6 _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YXh sys actual head C(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ Visit Site))(Yn _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qaw5.
Module Qaw6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavu Qavt Qeg QtD QaA Qc0 Qar Qap QaF Qai Qb4 QaN QjF Qaa Qac Qah QaV QaK QaB QaJ QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qavv Qavw Qavx Qavy Qiz Q4v QbN QaM Qb2 QU QlP Qap QaF QY Qav Qaw0 Qaw1 Qaw2 QVO Qca QbT Qbr Qe9 Qacf Qace QD9 QavQ QaA Qae Qaw3 Qaw4 QZ1 QtD.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qaw5.
Theorem YeHq input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b body sys ->Yl sys=Yl b ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
Yl t=Yl last/\
(exists tx log buf dir floor msg fence first packet stop,let owns:=QbF.Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
YaT head bs tx msg fence first owns/\Ygd head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\forall a,w2n a<scratchStart ->memory head a=memory ready a.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeHp input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut)as(head&last&ret&Head&Drive&End&Catalog&Words&Launch).
exists head,last,ret;exact(conj Head(conj Drive(conj End(conj Catalog Words)))).
Qed.
End Qaw6.
Module Qaw7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qav7 Qav9 QavH Qca Qez Qb1 Qar QB1 Qe2 Qe9 Qga Qjz QD9 Qacf Qace QaiU QY Qbl QbY QbN Qbr QaK Qa6 QbT Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavP QavQ QavR QavV QaF Qav Qbf QQw QaA Qc0 QbF QFo Q5P QavM QtD QaH Qky Qyp Qi0 QlP QZ Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import QavX Qmi Qan Qa6 QaV QavY Qap QavU QaF QBZ Qdj Qad QavZ QaM Qavr QfJ Qb2 Qob QrH Qave.
Theorem YeHr input ctxt s0 k b out sys lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->lower<=clock(snd(evaluate(body,sys))) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,YgR pl bo a ->memory t a=memory s a) ->YeH4 sys lower bs pl rows n bo arr cell(YgR pl bo).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell U P Prepared.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
refine(YeH6 input ctxt s0 k sys lower bs pl rows n bo arr cell _
D Root U P Prepared _).
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo7 input ctxt s0 k out body sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(YaE _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeHD input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)as(nib&Nib&Nlow&Sponge&PlLow).
exact(YeHc input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out(Yn _ _ _ _ _ _ Sys Path)Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia)ltac:(lia)Cell BufFit KeyEnd ltac:(lia)Cover Warm Catalog Leaf U P Run Cut).
Qed.
End Qaw7.
Module QBf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qav7 Qav9 QavH Qca Qez Qb1 Qar QB1 Qe2 Qe9 Qga Qjz QD9 Qacf Qace QaiU QY Qbl QbY QbN Qbr QaK Qa6 QbT Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavP QavQ QavR QavV QaF Qav Qbf QQw QaA Qc0 QbF QFo Q5P QavM QtD QaH Qky Qyp Qi0 QlP QZ Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import QavX Qmi Qan Qa6 QaV QavY Qap QavU QaF QBZ Qdj Qad QavZ QaM Qavr QfJ Qb2 Qob QrH Qave.
Import Qaw6 Qaw7 QacU QaJ FrameIterationWork.
Import Qys QaR.
Definition YeHs {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):=Y7 s bs tx msg fence first owns/\YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence).
Import QkB Ql7 Qas QaI.
Lemma YVF {F}(s t:state 64 F)hp owns rows:Yl t=Yl s ->Yc1 s hp owns rows ->Yc1 t hp owns rows.
Proof.
intros Frame[All Peers];split;[|exact Peers].
intros r I;destruct(All r I)as((Base&Width&Wide&Content) &Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Wide|]]]|exact Apart].
apply(YlA s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a)Frame).
Qed.
Lemma YeHt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:Yl t=Yl s ->YeHs bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->YeHs bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros Frame[Tables(hp&segments&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads)].
split.
- destruct Tables as(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YVF s t h owns _ Frame Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YVF s t hp _ _ Frame Group).
all:try exact(Yuc s t hp dir segments records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End QBf.
Module QPm.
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
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 Qd8 QmQ Qib Qbs QaW Qep QkB Qdh Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA.
Lemma Yvz {F}(s:state 64 F)hp top base specs xs ys:List.Forall2(YaR s base)specs xs ->List.Forall2(YaR s base)specs ys ->
(forall r,List.In r xs ->Ybd s hp r) ->(forall r,List.In r ys ->Ybd s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaR s base spec ?peer|-_=>assert(E:r=peer)by(apply(Ya8 s hp top r peer(Rx r(or_introl eq_refl))
(Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem YeHu {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YeCQ s pl rows n bs ->(exists idx,YFw s bo arr idx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n arr+128 ->YbR s bo arr pl rows n bs cell.
Proof.
intros(hp&os&fs&ws&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds)
(top&parts&records&zones&old&fresh&r&H' &Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Payload Journal Log Buf Al Lo End Before KeyEnd.
unfold Yo in H,H';rewrite H in H';injection H' as<-.
assert(Ident:os=old).
{ apply(Yvz s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(Rold:forall q,List.In q old ->YaB s hp q).
{ intros q I;exact(Strong q(in_or_app _ _ _(or_introl I))(or_introl I)). }
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+split.
*intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(_&Away).
split;[exact(Rold x I)|intros b k p m R S;exact(Away b k p m(or_introl R)S)].
*intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+split;[rewrite !map_app in Unique;exact(NoDup_app_remove_r _ _(NoDup_app_remove_r _ _ Unique))|split;[intros b k R;exact(Bounds b k(or_introl(or_introl R)))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer&In&Segment)]]Piece.
*exact(Apart b len p bytes(or_introl Prefix)Piece).
*pose proof(proj2(Yde s hp r p bytes Ready Piece));right;lia.
*apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+split.
*intros items Bind All;assert(items=old)by(exact(YuK s hp hp bs _ items old Bind B All Rold)).
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
*intros q K Q;rewrite Name in K;injection K as Eq.
assert(r=q)by(exact(Ya8 s hp hp r q(YaQ s hp r Ready)(YaQ s hp q Q)Eq));now subst.
+destruct Regions as(BlockRegion&_&Cell&K&S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj BlockRegion(conj Cell(conj K S))))))).
Qed.
End QPm.
Module Q21.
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
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 Qd8 QmQ Qib Qbs QaW Qep QkB Qdh Qev Qcm QnF Qk4 Qaq QeS Qae QaA QaH Qan Qa3 QaP Qk2 Qbd Qd7 QaD Qf0 QY QZ Qa6 Qbv QPm Qr7 Qys QaI.
Lemma YeHv {F}(s:state 64 F)bs rows members spec:List.Forall2(YaR s bs)rows members ->List.In spec rows ->exists r,List.In r members/\YaR s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item&I&R);exists item;split;[now right|exact R].
Qed.
Theorem YeHw {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp cell dir floor ceiling:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YFd s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yo s hp ->w2n YG<=w2n bs ->
(forall b k,journal_output_regions(YE bs)log bo arr b k ->YV b k bs 80) ->exists tab,Yyb s hp bs tab(journal_output_regions(YE bs)log bo arr).
Proof.
intros B(top&parts&records&zones&old&fresh&index&Ptr&D&Bl&Tr&Gr&Strong&Rest)Hp Floor Sep.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YeHv s bs _ _ YaF Bl(ltac:(apply in_or_app;right;now left)))as(r&In&Slot&Width&Stride).
change(Yau r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(_&Apart).
pose proof(Strong r(in_or_app _ _ _(or_introl In))(or_introl In))as Ready.
assert(Shape:r=Ymt(Yx r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YZ r(Yx r)88)by(left;auto).
pose proof(proj2(Yde s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yx r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yx r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YV in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YG)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yx r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Ycn8 s hp(Yx r)(table_arrays_at r)).
- now rewrite<-Shape.
- rewrite<-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.
Theorem YeHx {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx ceiling msg fence first:system_builder_geometry en bs tx arr buf floor ->YFw en bo arr oldidx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->Yof t bo(w2n arr+128)[(56,arr);(64,idx)] ->YeCQ t pl rows n bs ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFd t bs pl rows n bo arr tx log buf cell directory floor ceiling ->YbR t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor]
(h&key&l&owner&old&H&K&L&Cap&Low&Before&End&Gap&Out&Read)Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as<-;rewrite J in L;injection L as<-.
destruct Read as(B&_&Sponge&_&_&Apart&_);rewrite Bs in B;injection B as<-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YeHu t bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&Bt&_).
destruct(YeHw t bs pl rows n bo arr tx log buf hp cell directory floor ceiling Bt Scan Hp Sponge Apart)as(tab&R).
exists idx,hp,(YE bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End Q21.
Module Qaw8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qck QaR Q21 Qabl Qa9 QaW QaQ Qas QaH Qaa Qac QQ QT QN Qaf QJ QU Qad QY Qae QaI.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YeHy {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->exists hp account storage ac sc,Yo s hp/\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
Yan s tx 16(Yx account) /\Yan s tx 32(Yx storage) /\
Ybd s hp account/\Ybd s hp storage/\
Yan s(Yx account)24 ac/\Yan s(Yx storage)24 sc.
Proof.
intros(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&Ts&_&Bind&_&G&_).
destruct(YeHv s tx _ _(Build_record_table 16 20 24 32)Bind ltac:(cbn[tx_rows List.In];tauto))as(a&Ia&SlotA&_).
destruct(YeHv s tx _ _(Build_record_table 32 20 24 8)Bind ltac:(cbn[tx_rows List.In];tauto))as(d&Id&SlotD&_).
assert(Ready:forall r,List.In r fresh ->Ybd s hp r).
{ intros r I;apply(proj1(proj1 G r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
exists hp,a,d;eexists;eexists;exact(conj Ptr(conj Ts(conj SlotA(conj SlotD(conj(Ready a Ia)(conj(Ready d Id)
(conj(Yd7P s hp a(Ready a Ia))(Yd7P s hp d(Ready d Id))))))))).
Qed.
End Qaw8.
Module Qaw9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QC7 QBf Qaw8 QyY Qck QbN QaI QaR Qae Qj7 QkB QaH QfJ Qaa Qac QQ QG QT QN Qaf QJ QU Qas.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YMG {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes(s:state 64 F):=Y7 s bs tx msg fence first owns/\Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Lemma Y5A {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes:Yl t=Yl s ->YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s ->YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes t.
Proof.
intros Frame[Tables(hp&segments&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&DirAway&IndexAway)].
split.
- destruct Tables as(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YVF s t h owns _ Frame Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YVF s t hp _ _ Frame Group).
all:try exact(Yuc s t hp dir segments records zones Frame Dir).
all:try(intros b len Piece;apply DirAway;eapply YvX;[exact Dir|intros p k Q a V;exact(f_equal(fun st=>memory st a)Frame)|exact Piece]).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End Qaw9.
