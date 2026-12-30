From Candidate Require Import ProofBatch0054 ProofBatch0067 ProofBatch0047 ProofBatch0051 ProofBatch0040 ProofBatch0012 ProofBatch0011 ProofBatch0002 ProofBatch0044 ProofBatch0006 ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0024 ProofBatch0003 ProofBatch0023 ProofBatch0045 ProofBatch0046 ProofBatch0071 ProofBatch0069 ProofBatch0068 ProofBatch0057 ProofBatch0070 ProofBatch0076 ProofBatch0077 ProofBatch0074 ProofBatch0055 ProofBatch0079 ProofBatch0053 ProofBatch0020 ProofBatch0034 ProofBatch0001 ProofBatch0039 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0035 ProofBatch0037 ProofBatch0025 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0022 ProofBatch0014 ProofBatch0088 ProofBatch0104 ProofBatch0078 ProofBatch0093 ProofBatch0072 ProofBatch0063 ProofBatch0056 ProofBatch0080 ProofBatch0041 ProofBatch0103 ProofBatch0004 ProofBatch0060 ProofBatch0065 ProofBatch0059 ProofBatch0085 ProofBatch0090 ProofBatch0089 ProofBatch0019 ProofBatch0010 ProofBatch0058 ProofBatch0061 ProofBatch0086 ProofBatch0083 ProofBatch0064 ProofBatch0026 ProofBatch0009 ProofBatch0073 ProofBatch0005 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0091 ProofBatch0084 ProofBatch0092 ProofBatch0095 ProofBatch0097 ProofBatch0081 ProofBatch0101 ProofBatch0062 ProofBatch0075 ProofBatch0102 ProofBatch0096 ProofBatch0100 ProofBatch0082 ProofBatch0087 ProofBatch0094 ProofBatch0098 ProofBatch0099.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module Qboz.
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
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7P QiQ Qcy.
Import SourceSemantics Parameters.
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj QfG Qb69 Qb7S Qb7P Qb3O QZa QiQ Qb7T Qb7U Q1i.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd Qd4 QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qf6 Qeb Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5 QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaI Qar QbF QsG QsO QtL QfG Qb3N Q1i Qbh Qb9 QaQ QU QY QZ QbQ Qbq QbKU Qb7T Qbol Qbon Qboo QsS Qaz Qcq Qf0 QaA Qbs.
 
Import Qbou Qboy Qbot QK9 QjH Qep QsT Qkm Qae QaR.
 
Lemma Yh3p {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns ext:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):Yl v=Yl u ->YdP u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>Ycx parts records zones fence0 len0) /\
Y7 u bs tx msg fence first ext/\Yb9(sources)b0 u ->YdP v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>Ycx parts records zones fence0 len0) /\
Y7 v bs tx msg fence first ext/\Yb9(sources)b0 v.
Proof.
intros E(Sl&Ex&Kb);split;[exact(Yh3j u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Sl)|split;[exact(YuU u v bs tx msg fence first ext E Ex)|]].
intros b1 m a S C;change(memory(Yl v)a=memory b0 a);rewrite E;exact(Kb b1 m a S C).
Qed.
 
Theorem Yh3q input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycx parts records zones fence0 len0) /\Y7 s bs tx msg fence first ext/\Yb9(sources)b0 s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->
(forall b1 m,sources b1 m ->lo<=w2n b1) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycx parts records zones fence0 len0) /\Y7 t bs tx msg fence first ext/\Yb9(sources)b0 t.
Proof.
intros owns ext D start Root At Nib lo L F I U P Tri Arg Slot Row SegLo Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Ypq block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Yh3p s t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Eq Tri).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yh3p s en b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Entry Tri)as(SlE&ExE&KbE).
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yh3k en fin b0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv fence0 len0 sources Me SlE ExE KbE In SlotE RowE Exec)as(SlF&ExF&KbF).
pose proof(Yh3p fin before b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Next(conj SlF(conj ExF KbF)))as(SlB&ExB&KbB).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Root To),<-(Yk5 input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof ExB as(hb&_&_&_&Hb&_&Hmax&_&_&_&_&_&_&_&_&_&_&_&_&BoundsB).
assert(Inside:forall b1 m,sources b1 m ->lo<=w2n b1/\w2n b1+m<=w2n hb).
{ intros b1 m S;split;[exact(SegLo b1 m S)|exact(proj2(proj2(BoundsB b1 m(or_intror S))))]. }
destruct(Yh3o input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret fence0 len0 sources b0 hb
D(Yn _ _ _ _ _ _ Root To)Nb L F I U P SlB ExB KbB Hb Hmax Inside RunW ltac:(lia))as(SlL&ExL&KbL).
exact(Yh3p last t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Exit(conj SlL(conj ExL KbL))).
Qed.
End Qboz.
Module Qbp0.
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
Import Qasu Qdh Qjs QtL Qig QauB Qb7G QZE QkS QdW QQr Ql7 QBD Qhz Qfh Qep QiG Qau0.
Import Qb7H Qcj QsS Qaz.
 
Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR t bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s hp r) ->(forall r,List.In r old ->YaB t top r) ->YeZ s bs arr ->YeZ t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(YuK t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.
 
Import Qboq QjH Qep.
 
Theorem Yh3r {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycx parts records zones fence0 len0)in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YbA s msg ->YeZ s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\YeZ t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(Yf0F initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yeg s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=Yen s hp dir parts records zones).
set(pinned:=fun b k=>YMr bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,Yuu pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(Ycw s hp _ _ _ _ Live L Wide b k S).
- exact(Ynk s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yaw(Yuu pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YCc s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeDi initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=Ywc parts hp top).
assert(Shape:more=parts \/(more=Ypn parts hp top/\w2n hp+24<=w2n top))by(unfold more,Ywc;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,Ycx parts records zones b k ->Ycx more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcM t top dir more records zones).
{ refine(Yps s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape(Yar _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YCc s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YV in*;unfold YB in Cell;lia. }
assert(OwnBuf:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YB in Cell;[right|left];lia. }
assert(Fb:forall a,YB bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YB in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YB tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YB in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybd s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YAN t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YlA s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(Yeb7 s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(YdD index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(YkI s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaB s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Ft;unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yar _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(YY8 s t hp top dir parts records zones index(YdD index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(conj(Ret _ _ Packet)HeatT)(Ret _ _ SlabE)).
Qed.
End Qbp0.
Module Qbp1.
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
Example allocation_record_names:
(forallb(Qag.entry_ok(strlit "bs")YNw)(functions guestAst)=true/\keeps_key(strlit "bs")YNw allocation=true) /\
(forallb(Qag.entry_ok(strlit "ts")YNw)(functions guestAst)=true/\keeps_key(strlit "ts")YNw allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7E.
Import Qb7F QRu QsT Qae.
 
Theorem Yh3s {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Y7 s bs tx msg fence first(fun b k=>owns b k \/X b k) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp,Yo s hp ->exists top,Yo t top/\w2n hp<=w2n top) ->Y7 t bs tx msg fence first(fun b k=>owns b k \/X b k).
Proof.
intros owns M Base Root Low Before Hi Align KB Init Sep Ext Run Grow.
destruct(Yf0E initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv
M Base Root Low Before Hi Align KB Init Sep Run)as(Words&Rt&_).
pose proof Ext as(h&os&fs&ws&H&_&_&_&_&_&_&_&BsS&TsS&_).
destruct(Yzp s bs tx msg fence first h _ Ext H)as(old&fresh&warm&Bl&Tr&Wa&Gr&Rec).
destruct(Grow h H)as(top&Ht&Le).
pose proof Rt as(h2&_&_&_&H2&Al2&Max2&_&_&_&_&_&BsT&TsT&_).
unfold Yo in Ht,H2;rewrite Ht in H2;injection H2 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Rec t top Ht Al2(conj Le Max2));[rewrite BsT,BsS;reflexivity|rewrite TsT,TsS;reflexivity|exact Dom|exact Byte|].
intros a C;apply(Words h old fresh warm H Bl Tr Wa);[|exact C].
split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|intros b k c m O S;exact(A b k c m(or_introl O)S)].
Qed.
End Qbp1.
Module Qbp2.
Import Base Classical.
Import words.
Import panSem.
Import Qm0 Qez Qfd Qd8 Qdh Qig Qar Qae Qac QkB QXQ.
Open Scope N_scope.
Import finite_map.
Import QbP Qk4 QkS QtD Qig Qfd QaI QaR Qc0 QaW Qa9 QaQ Qas QbA Qae Qad Qcm Qbs QacU Qbd QY.
Import Qys Qm0 QauB QsT Qaq Qev.
 
Theorem Yh3t {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:YFd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,Ydp sources b len ->ceiling<=w2n b) ->exists hp index,Yo s hp/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\
Yau index=28/\YaB s hp index/\Yaw(Yuu(Ydp sources)buf)index.
Proof.
intros(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)Above.
exists hp,index;split;[exact H|split;[exact Name|split;[exact Width|split;[exact Ready|]]]].
intros b len c k[Sg|Sb]Seg.
- pose proof(proj2 Reads index Name Ready c k Seg);pose proof(Above b len Sg);unfold YV;lia.
- exact(Scratch b len c k Sb Seg).
Qed.
End Qbp2.
Module Qbp3.
Import Base Classical.
Import words.
Import panSem.
Import Qm0 Qez Qfd Qd8 Qdh Qig Qar Qae Qac QkB QXQ.
Open Scope N_scope.
Import finite_map.
Import QbP Qk4 QkS QtD Qig Qfd QaI QaR Qc0 QaW Qa9 QaQ Qas QbA Qad Qcm Qbs QacU Qbd QY.
Import Qys Qm0 QauB QsT Qaq.
Import Qbp2 Q1x Qb9 Qcj Qev Qae.
 
Definition Yh3u {F}(s:state 64 F)(segs:word 64->N->Prop)(buf:word 64):=forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->Yaw(Yuu segs buf)r.
Lemma Yh3v {F}(s t:state 64 F)segs buf:YLI s t ->Yh3u s segs buf ->Yh3u t segs buf.
Proof. intros O K h r H R N;destruct(O h r H R N)as(hp&Hs&Rs&Ns);exact(K hp r Hs Rs Ns). Qed.
 
Lemma Yh3w {F}(s t:state 64 F)hp top ix:Yo s hp ->YaB s hp ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->Yo t top ->YaB t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->YLI s t.
Proof.
intros H R N Ht Rt Nt h q P Rq Nq.
assert(A:Yx q=Yx ix)by(rewrite Nt in Nq;injection Nq as E;symmetry;exact E).
assert(E:q=ix)by exact(Ya8 t h top q ix(YaQ t h q Rq)(YaQ t top ix Rt)A).
subst q;exists hp;exact(conj H(conj R N)).
Qed.
 
Lemma Yh3x {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:YFd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,Ydp sources b len ->ceiling<=w2n b) ->Yh3u s(Ydp sources)buf.
Proof.
intros C Above h r Hh Rr Nr.
destruct(Yh3t s bs pl rows n bo arr tx log buf cell directory floor ceiling sources C Above)as(hp&ix&H&N&_&R&Ap).
assert(h=hp)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yx r=Yx ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Ya8 s hp hp r ix(YaQ s hp r Rr)(YaQ s hp ix R)A).
subst r;exact Ap.
Qed.
End Qbp3.
Module Qbp4.
Import Base Classical.
Import words.
Import panSem.
Import Qm0 Qez Qfd Qd8 Qdh Qig Qar Qae Qac QkB QXQ.
Open Scope N_scope.
Import finite_map.
Import QbP Qk4 QkS QtD Qig Qfd QaI QaR Qc0 QaW Qa9 QaQ Qas QbA Qad Qcm Qbs QacU Qbd QY.
Import Qys Qm0 QauB QsT Qaq.
Import Qbp2 Q1x Qb9 Qcj Qev Qae.
Import Qbp3.
 
Lemma Yh3y {F}(t:state 64 F)(segs:word 64->N->Prop)(buf:word 64)top ix:Yo t top ->YaB t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->Yaw(Yuu segs buf)ix ->Yh3u t segs buf.
Proof.
intros H R N Ap h r Hh Rr Nr.
assert(h=top)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yx r=Yx ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Ya8 t top top r ix(YaQ t top r Rr)(YaQ t top ix R)A).
subst r;exact Ap.
Qed.
End Qbp4.
Module Qbp5.
Import QauB Qar QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qasu Qdh Qjs QtL Qig QauB Qb7G QZE QkS QdW QQr Ql7 QBD Qhz Qfh QiG Qau0.
Import Qb7H Qcj QsS Qaz.
Import Qboq QjH Qep.
Import Qbp0 Qbp1 QbTT Qbp3 Qbp4 QsT Qkm Qev.
 
Theorem allocation_carry {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycx parts records zones fence0 len0)in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->let segs:=sources in
let ext:=fun p k=>owns p k \/segs p k in
Tables s ->YbA s msg ->YeZ s bs arr ->Y7 s bs tx msg fence first ext ->Yb9 segs b0 s ->Yh3u s segs buf ->(forall p k,segs p k ->w2n buf+64<=w2n p) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\YeZ t bs arr/\Y7 t bs tx msg fence first ext/\
Yb9 segs b0 t/\Yh3u t segs buf.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB segs ext Init Sep R0 Ex Keep Kai Above Run.
destruct(Yh3r initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv fence0 len0 M Base Root Low Before Hi Align KB Init Sep R0 Run)as(Final&Rows).
pose proof(Yeg s bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Init)as Plain.
pose proof Plain as(_&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&SX&Name&Width&Order&Ready&_).
pose proof Ex as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
assert(h=hp)by(unfold Yo in Ph,H;rewrite H in Ph;now injection Ph);subst h.
assert(Range:forall p n,Yuu segs buf p n ->88<=w2n p/\24<=n/\w2n p+n<=w2n hp).
{ intros p len[S|(-> & ->)];[exact(Bounds p len(or_intror S))|unfold sourceBase in Low;lia]. }
destruct(YeDi initial s t hp ix buf rv segs M Base Root H Al ltac:(lia)Max Width Ready(Kai hp ix H Ready Name)Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Ap&Origin&Words).
pose proof(proj1 Span)as Grow.
assert(Kt:Yb9 segs b0 t).
{ intros b len a S C;pose proof(Above b len S);destruct C as(Lo&End).
rewrite(Words b len a S(conj Lo End)ltac:(right;lia));exact(Keep b len a S(conj Lo End)). }
refine(conj Final(conj Rows(conj _(conj Kt _)))).
- apply(Yh3s initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv segs M Base Root Low Before Hi Align KB Plain Sep Ex Run).
intros p P;unfold Yo in P,H;rewrite H in P;injection P as<-;exists top;auto.
- refine(Yh3y t segs buf top(YdD ix arrays)Ptr New _ Ap).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
rewrite(Yar _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
Qed.
End Qbp5.
Module QAM.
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
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7P QiQ Qcy.
Import SourceSemantics Parameters.
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj Qai QaV QbKR QLz Qxz.
Import alignment.
Import Qb7H QbKS Qav.
Import Qbnl Qbop Qboq QsS Qaz.
Import Qx2 Qb7I QbKU QYk QbKV Qcj Qb9 Q1x QbKW QjH QBG Qb7A QbKT QfG Qb69 Qb7N QbKX QHb Qb7r QNc QBn Qb7h Qb7m QOS QzK Qby QbKY Ql7 QbKZ Qkm Qcn QbL Qco Qax Qfl QfE QiQ Qoy Qgc Qgn QauB Qev.
Import Qboz Qbp5 Qbp3 QsT Qep.
Definition Ykc {F}(b0 u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop) :=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let segs:=sources in
YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycx parts records zones fence0 len0) /\
Y7 u bs tx msg fence first(fun b k=>owns b k \/segs b k) /\
Yb9 segs b0 u/\ Yh3u u segs buf.
Lemma Yh3z {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop):Yl v=Yl u ->Ykc b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->Ykc b0 v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros E(S&Ex&K&A).
destruct(Yh3p u v b0 bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ _ fence0 len0 sources E(conj S(conj Ex K)))as(Sv&Ev&Kv).
exact(conj Sv(conj Ev(conj Kv(Yh3v _ _ _ _(YFq u v E)A)))).
Qed.
Theorem Yh40 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let Carry:=fun u=>Ykc b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yq3 false)s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA s msg ->YeZ s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YMQ s dir buf ->Ysv s bs ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->evaluate(Yq3 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yh)by exact(YP _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye7K false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yh6 g aw addr)by(change(Yh6(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
pose proof(Yfr2 input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnT s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnT m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yn _ _ _ _ _ _ Full A)as AR.
destruct(Yh3e input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YpT s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
assert(SgT:=YIM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(Yf1M input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Yf16 s g dir buf En Span)(YLo s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
destruct(Yh3z s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl&Ex&Ke&Ka).
destruct(Yh3q input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg
ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm&Em&Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yh3v _ _ _ _ Origin Ka)))).
destruct(Yh3z m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA&Ea&Ka0&Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M(Yae _ _ _ D)AR B Low Hi Align Key SlA Sa(YpT m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)as(Sz&_&Ez&Kz&Iz).
exact(Yh3z z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
End QAM.
Module Qbp6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn7 Qpp Qxf Qboj Qbok Qar QgV QY Qag QbF QZ Qcm Qx2 QQ Qbs QJ Qaq Qas Qne Qkm Qck Qa3.
Open Scope N_scope.
Import alignment.
Import Parameters.
Lemma Yh41 {F}(s t:state 64 F)ws bs pl msg X item:88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->(forall a,w2n pl+64<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Yg9 s ws bs pl msg X item ->Yg9 t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yj in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yrr s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(YfL s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P&E)|A].
+unfold YB in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Definition Yh42(pl bs a:word 64):=w2n pl+64<=w2n a/\w2n a+8<=w2n bs.
Lemma Yh43 bs pl rows n bo arr tx log buf fence first packet stop lo a:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=w2n a ->lo<=w2n a ->w2n bs<=w2n buf ->Yh42 pl bs a ->YfA owns lo bs arr buf a.
Proof.
intros owns L A B(Start&End);split;[lia|split;[lia|split;[now left|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- unfold owns,Yah,YS,Ydo,Ybq.
left;left;left;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Yh44 {F}(s t:state 64 F)bs pl msg X tx:Yh3U s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YmQ s t tx(Yh42 pl bs) ->
(forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yg9 s ws bs pl msg X item ->Yb9(YdF msg item)s t) ->Yh3U t t bs pl msg X.
Proof.
intros(L&ws&item&W&Data)Dom Byte G(_&Keep)Fields.
split;[exact L|exists ws,item;split;[now rewrite G|]].
pose proof Data as(_&_&_&_&_&_&_&High).
refine(YwI t ws bs pl msg(YdF msg item)X item _(fun b len J _=>High b len J)).
refine(Yh41 s t ws bs pl msg _ item L Dom Byte(Fields ws item W Data)
(fun a A E=>Keep a(conj A E)) (YwI s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
Lemma payload_at_tail {F}(s t:state 64 F)bs pl msg X tx:mapped s ->reached YbB s YbJ t ->Yh3U s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->YmQ s t tx(Yh42 pl bs) ->
(forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yg9 s ws bs pl msg X item ->Yb9(YdF msg item)s t) ->Yh3U t t bs pl msg X.
Proof.
intros M At Payload D B Obs Fields.
refine(Yh44 s t bs pl msg X tx Payload D B _ Obs Fields).
exact(proj2(Yal _ _(proj1 decoder_keeps_ws)YbB s _ _(proj1 M)ltac:(vm_compute;reflexivity)At)).
Qed.
End Qbp6.
Module Qbp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbk Qn0 QaR QN Qae.
Open Scope N_scope.
Import Ast.
Import Qfo Qxf Qpp Qbok QAM Qkm Qas QbP Qbp3 Qev QaA QbF Qar.
Local Opaque guestAst Yh.
Definition Yh45 {F}(s:state 64 F)bs pl tx msg fence first X:=88<=w2n pl/\exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
Yg9 s ws bs pl msg X item/\
Y7 s bs tx msg fence first(YdF msg item).
Definition Yh46 {F}(s:state 64 F)(fence:word 64):=forall h ix,Yo s h ->YaB s h ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->forall p k,YZ ix p k ->w2n p+k<=w2n fence.
Lemma Yh47 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 X R(Used:Prop):Ykc s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 R ->Yh46 s fence ->(forall hp,Yo s hp ->w2n hp<=w2n fence+len0) ->
(Used ->Yh45 s bs pl tx msg fence first X) ->exists Y:word 64->N->Prop,Ykc s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(fun b len=>R b len \/Y b len) /\
(forall p k,Y p k ->w2n fence<=w2n p/\w2n p+k<=w2n fence+len0) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
Yg9 s ws bs pl msg X item/\Y=YdF msg item).
Proof.
intros(Slab&RT&Keep&Kai)Ceiling Limit Seed.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Choose:exists Y:word 64->N->Prop,Y7 s bs tx msg fence first Y/\
(forall p k,Y p k ->w2n msg+176<=w2n p) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
Yg9 s ws bs pl msg X item/\Y=YdF msg item)).
{ destruct(classic Used)as[A|No].
- destruct(Seed A)as(_&ws&item&W&Data&Live).
exists(YdF msg item);split;[exact Live|split;[intros p k J;exact(proj2 J)|]].
intros _;exists ws,item;auto.
- exists(fun _ _=>False);split;[exact(Yej s bs tx msg fence first(fun _ _=>False)_ RT ltac:(intros p k C;contradiction))|].
split;[intros p k C;contradiction|contradiction]. }
destruct Choose as(Y&Live&Start&Bind).
pose proof Live as(h&os&fs&ws&H&_&_&_&_&FM&_&_&_&_&_&_&_&_&_&Bounds).
exists Y;split;[|split;[|exact Bind]].
- refine(conj Slab(conj(YM6 s bs tx msg fence first owns R Y RT Live)(conj(fun _ _ _ _ _=>eq_refl)_))).
intros hp ix P Ready Named b len c k[[S|Z]|B]J.
+exact(Kai hp ix P Ready Named b len c k(or_introl S)J).
+right;pose proof(Ceiling hp ix P Ready Named c k J);pose proof(Start b len Z);lia.
+exact(Kai hp ix P Ready Named b len c k(or_intror B)J).
- intros p k Z;pose proof(Start p k Z);pose proof(Bounds p k Z);pose proof(Limit h H);lia.
Qed.
Import Qac Qm3 Qaxn Qb9 Qcj Qys Qbp6 Qx2.
Lemma Yh48 {F}(s t:state 64 F)bs pl tx msg fence first X:Yl t=Yl s ->Yh45 s bs pl tx msg fence first X ->Yh45 t bs pl tx msg fence first X.
Proof.
intros E(L&ws&item&W&Data&RT).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[exact L|exists ws,item;split;[now rewrite G|]].
split;[exact(YO9 s t ws bs pl msg X item L E Data)|].
refine(Yi0 s t bs tx msg fence first _ RT(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)_ _).
- intros k _;now rewrite G.
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
Lemma Yh49 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence:Yl t=Yl s ->YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yh46 t fence.
Proof.
intros E(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)h ix P R N.
rewrite(f_equal(@globals 64 F)E:globals t=globals s),Name in N;injection N as A.
assert(ix=index)by exact(Ya8 s h hp ix index(YaQ _ _ _(Qaxn.ready_frame t s h ix(eq_sym E)R))
(YaQ _ _ _ Ready)(eq_sym A)).
subst ix;exact(proj2 Reads index Name Ready).
Qed.
Import Qboj QQ QJ QgV Qck Qag Qne.
Lemma Yh4A {F}(s t:state 64 F)bs pl tx msg X ws item:mapped s ->reached YbB s YbJ t ->88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yg9 s ws bs pl msg X item ->memaddrs t=memaddrs s ->be t=be s ->YmQ s t tx(Yh42 pl bs) ->Yb9(YdF msg item)s t ->Yh3U t t bs pl msg X.
Proof.
intros M At L W Data Dom Byte(_&Keep)High.
split;[exact L|exists ws,item;split].
- rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)YbB s _ _(proj1 M)ltac:(vm_compute;reflexivity)At));exact W.
- pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwI t ws bs pl msg(YdF msg item)X item _(fun b len J _=>InX b len J)).
exact(Yh41 s t ws bs pl msg _ item L Dom Byte High(fun a A E=>Keep a(conj A E))(YwI s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
End Qbp7.
Module Qbp8.
Import list.
Import pan_commonProps.
Import QRu Qd6.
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
Import Qas3 Qaq QaH Qae QZ Qas QaP QbN Qck QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qad QauV QatF QauO QauT Q1f QatE QauI Qep Qdh Qfd Q6Y Qb3 QJR QasA QE3 Qaue Qasd Qjw Qxz QdR.
Open Scope N_scope.
Import Qayr QaR QC7 QaW Qa9 QaQ Qbq QaH Qez Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr Qayw QauU QgV QbP Qayu Qib Qd8 QtL Qayy QaA QkS.
Import QeJ QZa Qb66 QawH QiA Qet SiteTracker Qew Qfw.
Import Qb67 Qb68 QfG Qb69 QjH QBG Qb7D QYk Qb7M Qb7N Qb7O Qvx Qb5D QWM QR6 Qak Qa3 QeE QcK Qb7w Qard Qb7A Qag QA6 Qay5 Qb7x Qbh QbF Qcm Qar QbnX Qk4 Qbnb Qf0 Qbnd QaxY Qb7E Ql7 QDs Qbnf.
Import Qbng QHb Qd6 Qas Qaq Qkm QZ.
 
Lemma Yh4B {F}(s:state 64 F)bs tx msg(owns:word 64->N->Prop)(packet:word 64)(len:N):owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->Yjy s bs tx msg owns(fun b n=>YV b n packet 96).
Proof.
intros Own Len Bs Tx Msg hp old fresh warm _ _ _ _(Ready&_)a Cell.
destruct Cell as[C|[C|[C|(r&b&k&I&S&W)]]].
- exists bs,80;split;[unfold YV;lia|exact C].
- exists tx,72;split;[unfold YV;lia|exact C].
- exists msg,176;split;[unfold YV;lia|exact C].
- exists b,k;split;[|exact W].
destruct(Ready r I)as(_&Ap);specialize(Ap packet len b k Own S);unfold YV in*;lia.
Qed.
 
Theorem Yh4C {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->YPf tailfin before tx.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Keep.
apply(Yh1I tailfin before bs tx msg fence first owns _ Tables(Yh4B tailfin bs tx msg owns packet len Own Len Bs Tx Msg)).
intros b n a Ap(Lo&Hi);apply Keep;intros i Li E;subst a.
rewrite Yq in Lo,Hi by lia;unfold YV in Ap;lia.
Qed.
End Qbp8.
Module Qbp9.
Import list.
Import pan_commonProps.
Import QRu Qd6.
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
Import Qas3 Qaq QaH Qae QZ Qas QaP QbN Qck QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qad QauV QatF QauO QauT Q1f QatE QauI Qep Qdh Qfd Q6Y Qb3 QJR QasA QE3 Qaue Qasd Qjw Qxz QdR.
Open Scope N_scope.
Import Qayr QaR QC7 QaW Qa9 QaQ Qbq QaH Qez Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr Qayw QauU QgV QbP Qayu Qib Qd8 QtL Qayy QaA QkS.
Import QeJ QZa Qb66 QawH QiA Qet SiteTracker Qew Qfw.
Import Qb67 Qb68 QfG Qb69 QjH QBG Qb7D QYk Qb7M Qb7N Qb7O Qvx Qb5D QWM QR6 Qak Qa3 QeE QcK Qb7w Qard Qb7A Qag QA6 Qay5 Qb7x Qbh QbF Qcm Qar QbnX Qk4 Qbnb Qf0 Qbnd QaxY Qb7E Ql7 QDs Qbnf.
Import Qbng QHb Qd6 Qas Qaq Qkm QZ.
Import Qbp8 QRu Qae.
 
Theorem Yh4D {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals tailfin)(strlit "heap_ptr") ->FLOOKUP(globals before)(strlit "bs")=FLOOKUP(globals tailfin)(strlit "bs") ->FLOOKUP(globals before)(strlit "ts")=FLOOKUP(globals tailfin)(strlit "ts") ->memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->Y7 before bs tx msg fence first owns.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Kh Kbs Kts Dom Byte Keep.
pose proof Tables as(h&os&fs&ws&H&Ah&Hi&_).
destruct(Yzp tailfin bs tx msg fence first h owns Tables H)as(old&fresh&warm&Bl&Tr&Wa&G&Rec).
assert(Hb:Yo before h)by(unfold Yo in*;rewrite Kh;exact H).
apply(Rec before h Hb Ah(conj(N.le_refl _)Hi)Kbs Kts Dom Byte).
intros a C;destruct(Yh4B tailfin bs tx msg owns packet len Own Len Bs Tx Msg h old fresh warm H Bl Tr Wa G a C)as(b&k&Ap&W).
apply Keep;intros i Li E;subst a;destruct W as(Lo&Up);rewrite Yq in Lo,Up by lia;unfold YV in Ap;lia.
Qed.
End Qbp9.
Module QbpA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qjp QhH Qfo Qpp Qxf Qboj Qbp7 QbNb Qar QT Qag QbF Q8G QZ QQ Qbp9 QFP Qaf QJ Qe9 QaR Qaq Qne QbN Qae Qa3.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Definition Yh4E {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:=exists ws item kb,w2n pl+64<=w2n ws/\YbG s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycf s ws bs/\Yks pl bs msg item/\
forall b len,YdF msg item b len ->YV b len packet 96.
Lemma Yh4F {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet(stop dir:word 64):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Y7 s bs tx msg fence first owns ->88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yh4E s bs pl rows n bo arr tx log buf msg fence first packet ->Yh45 t bs pl tx msg fence first(YZu t dir buf packet).
Proof.
intros owns RT L B Packet End D Byte Keep Keys World(ws&item&kb&PW& (Live&_&_&hp&old&fresh&warm&Layout&Away) &Placed&Loc&Gap).
pose proof Live as(h&Ptr&_&_&_&W&Slot&Width&Older&Ready).
destruct Layout as(H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa&G&ND&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
assert(Bounds:forall b len,YdF msg item b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Ready as(Base&_&Wide&R).
intros b len(J&_);exact(Yhi s hp _ _ _ _ R Base Wide b len J). }
assert(RH:Y7 s bs tx msg fence first(YdF msg item)).
{ exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|exact(conj ND Bounds)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b len c k(J&_)C;exact(Away r I b len c k(or_intror J)C). }
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
assert(RU:=YM6 s bs tx msg fence first owns(fun _ _=>False) (YdF msg item)
(Yej s bs tx msg fence first(fun p k=>owns p k \/False)_ RT ltac:(intros b k[J|[]];exact J))RH).
pose proof(Yh4D s t bs tx msg fence first _ packet(w2n stop-w2n packet)RU(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Packet Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto))
(Keys(strlit "ts")ltac:(cbn;tauto))D Byte Keep)as After.
split;[exact L|exists ws,item;split;[now rewrite World|split]].
- assert(Data:Yg9 s ws bs pl msg(YdF msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ hp Ready)(conj Loc(fun _ _ J=>J)))))))). }
refine(YwI t ws bs pl msg(YdF msg item)_ item _ _).
+refine(Yh3L s t ws bs pl msg _ item L D Byte _ _ Data).
*intros b len a J C;apply Keep;intros i I E;subst a.
pose proof(Gap b len J)as Apart;unfold YB in C;unfold YV in Apart.
rewrite Yq in C by lia;lia.
*intros a _ E;apply Keep;intros i I Eq;subst a;rewrite Yq in E by lia;lia.
+intros b len J _;destruct(Bounds b len J)as(Start&Size&Top).
left;refine(conj Start(conj Size(conj _(conj(Gap b len J)_)))).
*intros q Q;unfold Yo in Q,H;rewrite Keys in Q by(cbn;tauto);rewrite H in Q;injection Q as<-;exact Top.
*right;pose proof(proj2 J);lia.
- exact(Yej t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Lemma Yh4G {F}(sys after tailfin before:state 64 F)child:mapped sys ->reached sys_body sys Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached sys_body sys Yfb before ->FLOOKUP(globals before)(strlit "ws")=FLOOKUP(globals tailfin)(strlit "ws").
Proof.
intros M At Child Tail.
destruct(Yal _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)ltac:(vm_compute;reflexivity)At)as(Safe&Key).
rewrite(Yar _ _(proj1 decoder_keeps_ws)(Yay,after)
(YP _ _(proj1 M)_ _ At)Safe _ _ Child);cbn[snd];rewrite Key.
exact(proj2(Yal _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)ltac:(vm_compute;reflexivity)Tail)).
Qed.
End QbpA.
Module QbpB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qjp QhH Qfo Qpp Qxf Qboj Qbp7 QbNb Qar QT Qag QbF Q8G QZ QQ Qbp9 QFP Qaf QJ Qe9 QaR Qaq Qne QbN Qae Qa3.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Import QbpA Q0x Qn7 Qdv Qag QmY Qpq Qac QQ Qjp QbP.
Lemma Yh4H {F}(s t last:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:mapped s ->evaluate(Yo9,s)=(None,t) ->Yl last=Yl t ->Yh4E s bs pl rows n bo arr tx log buf msg fence first packet ->Yh4E last bs pl rows n bo arr tx log buf msg fence first packet.
Proof.
intros M Run E(ws&item&kb&PW&Prefix&Placed&Loc&Gap).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YOc s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k Yl2 \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yar k(fun _=>false)_(Yo9,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)Yo9=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists ws,item,kb;split;[exact PW|split;[|split;[|exact(conj Loc Gap)]]].
- refine(YxV ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix).
+exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
+exact(eq_trans(f_equal(@be 64 F)E)B).
+intros a _;now rewrite Mem.
- destruct Placed as(lo&hi&L&Forest).
destruct Prefix as((_&_&_&_&_&_& (_&Slot) &_&Older&_) &_).
exists lo,hi;split;[exact L|].
refine(Yrr s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
Qed.
End QbpB.
Module QbpC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmf QT Qaqd QaJ Qde FrameIterationWork QaX QaE QaC QJ Qac QbE QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation system_body:= (Yi guestFn_process_unchecked_system_transaction).
Section Resume.
Context {F:Type}.
Definition resumed(p:prog 64)(x t:state 64 F):Prop:=exists y,evaluate(p,x)=(None,y) /\Yl y=Yl t/\clock y=clock t/\
forall name,name=strlit "done" \/name=strlit "go" ->FLOOKUP(locals y)name=FLOOKUP(locals x)name.
Lemma Yh4I g p q x z t:child_run(If g p q)x q z ->resumed q z t ->resumed(If g p q)x t.
Proof.
intros Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists y;split;[|auto].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
cbn;destruct(negb _);congruence.
Qed.
Lemma Yh4J key sh e p x z t:key<>strlit "done" ->key<>strlit "go" ->child_run(Dec key sh e p)x p z ->resumed p z t ->resumed(Dec key sh e p)x t.
Proof.
intros D G Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists(YcQ x y key);split.
- rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end.
unfold set_var in Eval;now rewrite Eval.
- split;[exact Fr|split;[exact T|]].
intros name I;assert(N:key<>name)by(destruct I as[-> | ->];assumption).
specialize(Keys name I);unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals x)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite Keys;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Lemma resume_dispatch(x t:state 64 F):code x=Yh ->evaluate(YA,x)=(None,t) ->resumed YA x t.
Proof.
intros C Run;exists t;split;[exact Run|split;[reflexivity|split;[reflexivity|]]].
intros key I.
destruct(YaL YI YA x)as(k&W).
destruct(YSh x t Run)as(b&B).
destruct(Yha _ _ _ _ C B Run W)as(z&j&J& [(rv&R& -> &_)|(exn&h&R&Handler&H&_)]).
- reflexivity.
- destruct(YCf _ _ _ _ _ Handler H)as(vs&pc&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[-> | ->];reflexivity.
Qed.
End Resume.
Lemma Yh4K {F}(x z:state 64 F)p:child_run(Dec(strlit "done")One(Const(n2w 0))p)x p z ->z=Ya0 x.
Proof. intros Edge;inversion Edge;subst;match goal with H:eval _ _=_|- _=>injection H as<-;reflexivity end. Qed.
Lemma Yh4L {F}(u x y:state 64 F):follows_route dispatch_edges YU u YA x ->code x=Yh ->evaluate(YA,x)=(None,y) ->resumed YfX(Ya0 u)y.
Proof.
intros R Code Run.
destruct R as(q&a&Q&A&R);injection Q as<-.
destruct R as(q&b&Q&B&R);injection Q as<-.
assert(a=Ya0 u).
{ exact(Yh4K _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct R as(q&c&Q&C&R);injection Q as<-.
destruct R as(q&d&Q&D&R);injection Q as<-.
destruct R as(q&e&Q&E&R);injection Q as<-.
destruct R as(q&f&Q&F0&R);injection Q as<-.
destruct R as(q&g&Q&G&_& ->);injection Q as<-.
pose proof(resume_dispatch _ _ Code Run)as L0.
pose proof(Yh4J(strlit "err")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)G L0)as L1.
pose proof(Yh4I _ _ _ _ _ y F0 L1)as L2.
pose proof(Yh4J(strlit "pc")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)E L2)as L3.
pose proof(Yh4I _ _ _ _ _ y D L3)as L4.
exact(Yh4I _ _ _ _ _ y C L4).
Qed.
End QbpC.
Module QbpD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcM QaV QbpC QT QU Qbc Qaqd QaJ Qde FrameIterationWork Qba QaX Qbx Qa1 QaK Qcg QaE QaC Qaf QJ Qac QahH Qaa QN QG Qat QbH7 QZ1.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation system_body:= (Yi guestFn_process_unchecked_system_transaction).
Lemma Yh4M {F}(u x y:state 64 F):follows_route dispatch_edges YU u YA x ->code x=Yh ->evaluate(YA,x)=(None,y) ->exists z,evaluate(YU,u)=(None,z) /\Yl z=Yl y/\
clock z=clock y/\eval z Yap=eval u Yap.
Proof.
intros Path Code Call.
destruct(Yh4L u x y Path Code Call)as(v&Step&Frame&T&Keys).
assert(Done:Ya v(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Keys _(or_introl eq_refl));apply YaS. }
assert(Skip:evaluate(Ybu,v)=(None,v)).
{ cbv[Ybu YU Yi guestFn_run_frames body].
rewrite evaluate_eqn;cbn[evaluate_body].
lazymatch goal with|- context[eval v ?g]=>assert(Off:eval v g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Done;reflexivity);rewrite Off end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false.
rewrite evaluate_eqn;reflexivity. }
exists(YcQ u v(strlit "done"));split.
- change(evaluate(Dec(strlit "done")One(Const(n2w 0))(Seq YfX Ybu),u)=(None,YcQ u v(strlit "done"))).
assert(Both:evaluate(Seq YfX Ybu,Ya0 u)=(None,v)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Step;exact Skip. }
rewrite evaluate_eqn;cbn[evaluate_body eval].
unfold Ya0,set_var in Both;rewrite Both;match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end;reflexivity.
- split;[exact Frame|split;[exact T|]].
cbn[Yap eval];unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals u)(strlit "done"));rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite(Keys _(or_intror eq_refl));cbn[Ya0 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yh4N {F}(head last x:state 64 F)j:frame_trace(Yc0 head)last j ->Qbx.driver_prefix head x ->exists k,frame_trace x last k.
Proof.
intros Trace P;induction P as[|a b P IH On Step];[now exists j|].
destruct IH as(k&T);inversion T;subst.
- unfold Yam in On.
match goal with H:eval _ Yap=_|- _=>rewrite H in On end;discriminate On.
- match goal with H:frame_trace ?u _ _|- _=>assert(u=b)by congruence;subst u;eauto end.
Qed.
Theorem Yh4O {F}(start sys head x y last:state 64 F)rv:code start=Yh ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head YA x ->evaluate(YA,x)=(None,y) ->exists z,Qbx.driver_prefix head z/\Yam Yap z=true/\Yl z=Yl y/\clock z=clock y.
Proof.
intros C Base Hd Drive At Run.
destruct(YdZV _ _ _ _ system_body start sys x dispatch_iteration_route
ltac:(vm_compute;reflexivity)C Base(Yn _ _ _ _ _ _ Hd At))as(iter&I&R).
destruct(Yffi start sys iter C Base I)as(h&pre&Visit&Past&On&Eq).
assert(h=head)by(exact(YXh sys h head(YP _ _ C _ _ Base)Visit Hd)).
subst h iter.
destruct(Yh4M _ x y R(YP _ _ C _ _(Yn _ _ _ _ _ _ Base(Yn _ _ _ _ _ _ Hd At)))Run)as(z&Step&Frame&T&Guard).
pose proof(prefix_next head pre z Past On Step)as Next.
exists z;split;[exact Next|split;[|auto]].
destruct(YaL YI driver head)as(k&Work).
destruct(YahW _ _ _ _ Drive Work)as(fin&j&Trace&_).
destruct(Yh4N head fin z j Trace Next)as(cost&Rest).
inversion Rest;subst;try assumption.
destruct(YeL pre On)as(w&G&Pos&_).
change(eval(dec_clock pre)Yap=Some(ValWord w))in G.
match goal with H:eval _ Yap=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
Lemma Yh4P {F}(head z:state 64 F)lower:lower<=clock(snd(evaluate(driver,head))) ->Qbx.driver_prefix head z ->Yam Yap z=true ->lower<clock z.
Proof.
intros Time Prefix On.
destruct(YeL z On)as(w&G&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _(Yck head z Prefix)(while_body_run _ _ _ w G Pos Tick))as Iter.
pose proof(YaO _ _ _ _ Iter)as End.
destruct(evaluate(YU,dec_clock z))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock z-1)in Le.
change(clock(snd(evaluate(driver,head)))<=clock last)in End;lia.
Qed.
End QbpD.
Module QbpE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qb56 Qbx Qba FrameIterationWork Qa1 QbZ Qde QaK Qaf QJ QT QN Qax QQX Qao SiteTracker Qdu QbU Qci Qjq Q4z Qac.
Open Scope N_scope.
Definition finish_header(p:prog 64):bool:=match p with|If(Cmp NotEqual(Var Local x)(panLang.Const _))(Seq panLang.Skip(Seq(panLang.Call _ f[])_))_=>bool_decide(x=strlit "done" /\f=strlit "frame_epilogue")
|_=>false end.
Definition Yh4Q:=Eval vm_compute in call_closure 5000[](Qdu.callees YU).
Definition Yh4R:=Ydx Yh4Q.
Local Example iteration_scope:forallb(YaG finish_header Yh4R)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yh4R)(functions guestAst)=true/\
excludes_site(fun _=>false)Yh4R YU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yh4S {F} p(s t:state 64 F):forallb(fun q=>negb(finish_header q))(subs p)=true ->lreach p s Ybu t ->False.
Proof.
intros Check L;pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
Qed.
Theorem Yh4T {F}(head mid:state 64 F):code head=Yh ->reached driver head Ybu mid ->exists x,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YfX,Ya0(dec_clock x))=(None,mid).
Proof.
intros C At;destruct(Yev7 head _ mid At)as[(Bad&_)|[(Bad&_)|[Bad|[(Bad&_)|(x&Past&On&Inside)]]]];try discriminate Bad.
destruct iteration_scope as(Marks&Calls&Safe).
assert(Cx:code(dec_clock x)=Yh).
{ change(code x=Yh);clear Inside On At;induction Past as[|a b P IH G E];[exact C|].
exact(eq_trans(evaluate_code_invariant _ _ _ _ E)IH). }
pose proof(YM3 _ _ _ _ _ _ Marks Calls Safe Cx Inside eq_refl)as L.
change(lreach(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfX Ybu))(dec_clock x)Ybu mid)in L.
apply YlZ in L as[(Bad&_)|(v&V&_&L)];[discriminate Bad|].
change(Some(ValWord(n2w 0))=Some v)in V;injection V as<-.
apply YeD in L as[(Bad&_)|[Wrong|(u&Step&End)]];[discriminate Bad|exfalso;eapply Yh4S;[|exact Wrong];vm_compute;reflexivity|].
apply YFB in End as[(_& ->)|(w&Guard&Child)].
- exists x;auto.
- destruct(negb(bool_decide(w=n2w 0)));exfalso;refine(Yh4S _ _ _ _ Child);vm_compute;reflexivity.
Qed.
End QbpE.
Module QbpF.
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
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qbx QO7 Qqf Qfq.
Lemma Yh4U {F}(s x z:state 64 F)j:frame_trace x z j ->driver_prefix s x ->driver_prefix s z.
Proof.
intros T;induction T;intro P;[exact P|apply IHT;eapply prefix_next;eassumption].
Qed.
End QbpF.
Module QbpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbpD Qhr QT QdY QU Qde FrameIterationWork Qba Qbx Q5L Qa1 QaK Qcg QaE QaC QbpE QJ Qac QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation system_body:= (Yi guestFn_process_unchecked_system_transaction).
Import QaJ QbpF QmY QaV QcM QwM QbZ Qje Qaf.
Lemma Yh4V {F}(s t:state 64 F)k:k<>strlit "go" ->FLOOKUP(locals(YcQ s t k))(strlit "go")=FLOOKUP(locals t)(strlit "go").
Proof.
intros D;unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals s)k);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];repeat match goal with|- context[decide ?P]=>destruct(decide P);[congruence|]end;reflexivity.
Qed.
Lemma Yh4W {F}(head last:state 64 F)rv:code head=Yh ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->exists x mid ep fin,Qbx.driver_prefix head x/\Yam Yap x=true/\
clock last<clock x/\Yl mid=Yl x/\
evaluate(QdY.epilogue_call,mid)=(None,ep) /\
evaluate(Yo9,ep)=(None,fin) /\Yl last=Yl fin.
Proof.
intros C Run;destruct(YaL YI driver head)as(k&Work).
destruct(YahW _ _ _ _ Run Work)as(z&j&Trace&E&_).
assert(Off:eval z Yap=Some(ValWord(n2w 0))).
{ clear E;induction Trace;assumption. }
pose proof(Yh4U head(Yc0 head)z j Trace(prefix_entry head))as Past.
clear Trace;inversion Past as[|x v Prefix On Step];subst.
- cbn[Yap eval Yc0 set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate Off.
- destruct(YeL x On)as(w&Guard&Pos&Cl).
pose proof(Yck head _ Past)as Here.
pose proof(YaO _ _ _ _ Here)as Time;rewrite Run in Time.
destruct(evaluate(Yb7,z))as[res final]eqn:Loop;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Loop).
pose proof(evaluate_clock _ _ _ _ Step)as Clock;change(clock z<=clock x-1)in Clock.
assert(Cx:code(dec_clock x)=Yh)by exact(YP _ _ C _ _(Yck head x Prefix)).
assert(NotGo:FLOOKUP(locals z)(strlit "go")<>FLOOKUP(locals x)(strlit "go")).
{ intros Q;cbn[Yap eval]in Off,Guard;rewrite Q,Guard in Off;injection Off as Eq;contradiction. }
destruct(YbMP(dec_clock x)z Cx Step)as[(mid&fin&Sel&Done&Frame&Finish&Eq)|(pc&u&_&Call&Eq)].
+destruct(Yevr mid fin Done Finish)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*exists x,mid,ep,fin;split;[exact Prefix|split;[exact On|split;[lia|]]].
refine(conj Frame(conj Epi(conj Root _)));rewrite Eq in E;exact E.
*exfalso;apply NotGo;rewrite Eq;unfold YcQ;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];rewrite(YfS0(strlit "go")YfN eq_refl _ _ _ Arm Logic.I),
(YfS0(strlit "go")QdY.epilogue_call eq_refl _ _ _ Epi Logic.I),
(YfS0(strlit "go")YfX eq_refl _ _ _ Sel Logic.I);cbn[Ya0 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exfalso;apply NotGo;rewrite Eq;unfold YjN.
do 3(rewrite Yh4V by discriminate).
rewrite(YfS0(strlit "go")YA eq_refl _ _ _ Call Logic.I);cbn[Ybk Ya0 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbpG.
Module QbpH.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarU Qas Qf6 QdB Qma QkH Qa3 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qad Qae QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QawB QawC QaI QBf QWL Qw5 Qb3 QaH QY Qef QDs.
Import lemmas.
Import Qbh Qfh QZ.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:Ybd s hp r ->Yh6 s(Yx r)key ->memaddrs t=memaddrs s ->(forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->Yh6 t(Yx r)key.
Proof.
intros(Base&Width&Wide&Rep)(i&count&keys&stride&ord&j&C&I&K&S&O&L& ->)Dom Keep.
pose proof(Ycw s hp _ _ _ _ Rep Base Wide(Yx r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Head).
destruct Rep as(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_).
destruct Lay as((_&_&_) &_&_&Pc&_&_&_&_&_&Count&Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as<-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->Yan s(Yx r)off v ->Yan t(Yx r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Keep(Yx r)88 _(or_introl(conj eq_refl eq_refl)));[exact V|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia)C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia)K)|split;[exact(Slot 8 _ ltac:(lia)S)|split;[exact(Slot 48 _ ltac:(lia)O)|split;[|reflexivity]]]]]].
rewrite(Keep(array_order(table_arrays_at r)) ((YcX(table_arrays_at r)+1)*8)_(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));[exact L|]. unfold YB,Yfq;rewrite Eq;split;rewrite<-(n2w_w2n i)at 1;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panLang.
Import Qck QgV QlZ Qb5C.
End QbpH.
Module QwU.
Import panProps.
Import QaQ Qaq QY Qae Qfh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QgV QlZ Qas Qa3 QaH Qef Qeo QdB Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Import Qay2 Qb5C QawC QaI Qakw Qma QbpH QDs Qck Qay3 QaH QaE3 QaE4 Qbnf Qbng Qbnq QaR QaxY QaW Qfh.
Definition Ykd {F}(s t:state 64 F)tx:=memaddrs t=memaddrs s/\be t=be s/\YPf s t tx.
Lemma YUv {F}(s:state 64 F)tx:Ykd s s tx.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|intros h r R B p n a S W;reflexivity]]]. Qed.
Lemma YDG {F}(s u v:state 64 F)tx:Yl v=Yl u ->Ykd s u tx ->Ykd s v tx.
Proof. intros E(D&B&Field&Keep);split;[exact(eq_trans(f_equal(@memaddrs 64 F)E)D)|split;[exact(eq_trans(f_equal(@be 64 F)E)B)|split]].
- exact(eq_trans(f_equal(fun z=>Yj z tx 32)E)Field).
- intros hp src R Slot p n a Seg W;exact(eq_trans(f_equal(fun z=>memory z a)E)(Keep hp src R Slot p n a Seg W)).
Qed.
Lemma YIs {F}(s u v:state 64 F)p res tx:Ykd s u tx ->evaluate(p,u)=(res,v) ->YPf u v tx ->Ykd s v tx.
Proof. intros(D&B&O)Run Next;destruct(evaluate_invariants _ _ _ _ Run)as(Dv&_&Bv&_);exact(conj(eq_trans Dv D)(conj(eq_trans Bv B)(Yh1K s u v tx O D B Next))). Qed.
Lemma Yh4X {F}(s u v:state 64 F)bs tx msg fence first owns addr:Y7 s bs tx msg fence first owns ->Ykd s u tx ->Ykd s v tx ->Ynq u tx addr ->Ynq v tx addr.
Proof.
intros(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (Du&Bu&U) (Dv&Bv&V) (tab&Slot&Key).
destruct(YDQ _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Cell&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yan s tx 32(Yx src))in Cell;pose proof(proj2 Cell)as Fld.
assert(tab=Yx src)by(rewrite(proj1 U),Fld in Slot;now injection Slot);subst tab.
pose proof(proj1(proj1 G src Member))as Ready.
exists(Yx src);split;[exact(eq_trans(proj1 V)Fld)|].
apply(Qbnf.indexed_row_key_segment_frame u v hp src addr(Yh1J s u tx hp src U Du Bu Ready Fld)Key(eq_trans Dv(eq_sym Du))).
intros b n a R W;exact(eq_trans(proj2 V hp src Ready Fld b n a R W)(eq_sym(proj2 U hp src Ready Fld b n a R W))).
Qed.
End QwU.
Module QbpI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaxv Qaxy QaE2 Qax Qdm Qcl QlZ QgV Qck QcP QaX QGn QUK Qbj QJ QN QT Qaf Qaa QG Qac QU Qay0 Qb5C QDs Qae Qfh Qa3 Qas QaH Qay2 QawC QaI Qakw Qma Qas7 Qaxw Qay1 Qaxz QaE3 QaE4 Qef Qeo QdB Qaq QY.
Open Scope N_scope.
Lemma reusable_item_returns_indexed_address {F}(s t:state 64 F)hp item index addr value:Ybd s hp item ->Ya s(strlit "t")(Yx item) ->Ya s(strlit "ordinal")index ->evaluate(Yi guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;value])),t) ->exists key,addr=ValWord key/\Yh6 s(Yx item)key.
Proof.
intros Ready T I Run;destruct Ready as(_&_&_&_&_&_&_&_&count&next&live&slots&Lay&_&_&_&_&_&Shape).
destruct Lay as(_&_&_&_&_&_&Stride&Keys&Nodes&Count&Order).
destruct(Ybkj _ _ _ _ _ _ T I Count Run)as[Bad|(Below&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(_&root&tag&Tree&_)];[change(w2n index<0)in Below;lia|].
destruct Tree as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows index Below)as(leaf&Selected&Live).
destruct(YeP6 _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_&Values)];[discriminate Bad|].
injection Values as Key Value;exists(array_keys(table_arrays_at item)+leaf*n2w(Qas.table_stride item))%w;split;[exact Key|].
exists index,count,(array_keys(table_arrays_at item)),(n2w(Qas.table_stride item)),(array_order(table_arrays_at item)),leaf.
exact(conj Count(conj Below(conj Keys(conj Stride(conj Order(conj Selected eq_refl)))))).
Qed.
End QbpI.
Module QbpJ.
Import QaQ Qaq QY Qae Qfh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QgV QlZ Qas Qa3 QaH Qef Qeo QdB Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Import Qay2 Qb5C QawC QaI Qakw Qma QbpH QDs Qck Qay3 QaH QaE3 QaE4 QwU Qbng Qbnq QaR QaxY QaW Qfh QbpI.
Definition reusable_item_returns_indexed_address {F}:=@QbpI.reusable_item_returns_indexed_address F.
Theorem Yh4Y {F}(initial s scan:state 64 F)bs tx msg fence first owns:code initial=Yh ->reached QG.entry_call initial YbJ s ->reached YbJ s Ygm scan ->Y7 s bs tx msg fence first owns ->Ykd s scan tx ->exists addr,eval scan(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\Ynq scan tx addr.
Proof.
intros Code Root At(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (D&B&Snapshot).
destruct(YDQ _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Slot&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yan s tx 32(Yx src))in Slot.
pose proof(Yh1J s scan tx hp src Snapshot D B(proj1(proj1 G src Member))(proj2 Slot))as R.
pose proof(YP _ _ Code _ _ Root)as C.
destruct(YeOz YbJ initial s scan storage_outer_scan_scope Code Root At)as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
pose proof(YeP3 s y tx(Yx src)C Ts Slot Y)as Tab.
destruct(YeP8 y(strlit "outer")(strlit "i")ls rt(Yx src)
(YP _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybd(set_locals ls(dec_clock y))hp src).
{ apply(Ydi8 scan _ hp src R);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_item_returns_indexed_address _ _ hp src i a ptr View Arg Ord Row)as(addr& -> &Indexed).
exists addr;split;[exact Address|exists(Yx src);split;[exact(eq_trans(proj1 Snapshot)(proj2 Slot))|]].
change(Yh6(Yl scan)(Yx src)addr);rewrite Frame;exact Indexed.
Qed.
End QbpJ.
Module Qu4.
Import Qaq QmF Qcp QY Qae Qfh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QgV QlZ Qas Qa3 QaH Qef Qeo QdB Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Import Qay2 Qb5C QawC QaI Qakw Qma QbpH QDs Qck Qay3 QaH QbpJ QwU Qbng Qxm QiN QeQ Qt6 QzO Qbnq QaR.
Definition Yia {F}(s:state 64 F)tx hp outer sources:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yan s tx 32(Yx outer) /\
YaP s hp outer/\Yhc s(Yx outer)(n2w(Yau outer)*n2w 8)%w(Yf8 sources).
Lemma Yh4Z {F}(s:state 64 F)tx hp log kbuf outer sources:YmL s tx hp log kbuf outer sources ->Yia s tx hp outer sources.
Proof.
intros(Ts&Slot&_&_&_&_&_&_& (R&_) &T).
exact(conj Ts(conj Slot(conj R T))).
Qed.
Lemma YMf {F}(s t:state 64 F)tx hp outer sources:Yia s tx hp outer sources ->Ykd s t tx ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->Yia t tx hp outer sources.
Proof.
intros(_&Slot&R&Terminal)(Dom&Byte&Outer)Ts.
pose proof(proj2 Outer hp outer(proj1 R)(proj2 Slot))as Words.
split;[exact Ts|split].
- destruct Slot as(D&Field);split;[rewrite Dom;exact D|exact(eq_trans(proj1 Outer)Field)].
- exact(conj(Yeq s t hp outer R Dom Byte Words)(YWV s t hp outer _ _ R Dom Words Terminal)).
Qed.
Theorem Yh4a {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:code initial=Yh ->reached QG.entry_call initial YbJ s ->reached YbJ s Ygm scan ->Y7 s bs tx msg fence first owns ->Yia s tx hp outer sources ->Ykd s scan tx ->Ya scan(strlit "inner")inner ->exists row,List.In row sources/\Yx row=inner/\Yau row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(Yh4Y initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr&Addr&_).
destruct Directory as(Ts&Slot&Row0&Terminal).
destruct Snap as(Dom&Endian&Kept).
pose proof(proj2 Kept hp outer(proj1 Row0)(proj2 Slot))as Words.
pose proof(Yeq s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(YWV s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(YeJL scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(YP _ _ Code _ _ Root)as C.
destruct(YeOz YbJ initial s scan storage_outer_scan_scope Code Root At)as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
rewrite Addr in Address;injection Address as<-;unfold Ya in Inner;rewrite Inner in Ptr;injection Ptr as<-.
pose proof(YeP3 s y tx(Yx outer)C Ts Slot Y)as Tab.
destruct(YeP8 y(strlit "outer")(strlit "i")ls rt(Yx outer)
(YP _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybd(set_locals ls(dec_clock y))hp outer).
{ apply(Ydi8 scan _ hp outer Ready);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(Yevh _ _ hp outer i addr inner View Arg Ord Row)as(count&leaf&Count&Ix&Selected&Key&Value&_).
assert(Entry:exists count i leaf,Yan scan(Yx outer)24 count/\w2n i<w2n count/\memory scan(Yfq(array_order(table_arrays_at outer))i)=Word leaf/\memory scan(YbQ(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(YeP9(Yl scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt&ord&j&Rd&Lt&Order&V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row&Member&Place&Width).
exists row;exact(conj Member(conj Place Width)).
Qed.
End Qu4.
Module QbpK.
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
Import QNV Q7y QaD QkZ Qe0 Qki Qar Qdv QDg QiX Qa2 Qbu Qde Qeh QY QU Qaf.
Import Qb53 Qaqz QYr ProtectedGlobal.
Import Qb54 Qb58 Qb56 QxL Qb55 Qb57 Qhr QdY Qayf Qbx Qba Qa1 QbZ QaK FrameIterationWork Qgd.
Import panLang.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Qce QoF Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QCx QRU Qak QWe Quh Qb3x Qb3y QiR Qb49 Qb48 QoG Qtm Qzq QadK Qa8.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah QL2 QbX Qrx Qhr Qkf QaM Qcc Qag Qay QhU Qa0 QbJ Qbc QdY QaC Qpq Qb5K Qb5L QmY QId Qcr QIq Qb5J QwM Qb57.
Import Base.
Import panSem.
Import QxL QBg Qbh Qbs Q8G Qb7B Qd6 QaP Qar QaA Qcj Qb9 Qad QsD Qb8r Qb4z QCX Ql7 Qkm Qaq QmF Qcp QY Qae Qfh Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QgV QlZ Qas Qa3 Qef Qeo QdB Qac QU QG QQ QN QT Qaf QJ Qaa Qay2 Qb5C QawC QaI Qakw Qma QbpH QDs Qck Qay3 QaH QbpJ QwU Qbng Qxm QiN QeQ Qt6 QzO Qbnq QaR.
Import panProps.
Import QaQ Qaq QaE3 QaE4 Qbnf Qbng Qbnq QaR QaxY QaW Qfh.
Import list.
Import pan_commonProps.
Import QRu Qd6.
Import lemmas.
Import alignment.
Import Qas3 Qaq Qae Qas QaP QbN Qck QG Qaa Qab Qad QauV QatF QauT Q1f QatE QauI Qdh Q6Y Qb3 QJR QasA QE3 Qaue Qasd Qjw Qxz QdR Qayr QaR QC7 QaW Qa9 QaQ Qbq Qez Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr Qayw QauU QgV QbP Qayu Qib Qd8 QtL Qayy QaA QkS.
Import QeJ QZa Qb66 QawH QiA Qet SiteTracker Qew Qfw.
Import Qb67 Qb68 QfG Qb69 QjH QBG Qb7D QYk Qb7M Qb7N QHb Qb7O Qvx Qb5D QWM QR6 Qa3 QeE QcK Qb7w Qard Qb7A Qag QA6 Qay5 Qb7x Qbh QbF Qcm Qar QbnX Qk4 Qbnb Qf0 Qbnd QaxY Qb7E Ql7 QDs Qbnf Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qac QbJ QbZ Qxp Qa0.
Import FrameIterationWork QfN Qa1.
Import Qba Qde Qa3U QcW QbM QCW.
Import QmY Qa5x QbX Qa2 Qaf ProtectedGlobal Qto QJ.
Import Qb5N QsT Qu4 QwU Qbng Qkm Qpq Qb4z.
Section DriverReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrV x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
 
 
End DriverReturnLive.
End QbpK.
Module QbpL.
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
Import QNV Q7y QaD QkZ Qe0 Qki Qar Qdv QDg QiX Qa2 Qbu Qde Qeh QY QU Qaf.
Import Qb53 Qaqz QYr ProtectedGlobal.
Import Qb54 Qb58 Qb56 QxL Qb55 Qb57 Qhr QdY Qayf Qbx Qba Qa1 QbZ QaK FrameIterationWork Qgd.
Import panLang.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Qce QoF Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QCx QRU Qak QWe Quh Qb3x Qb3y QiR Qb49 Qb48 QoG Qtm Qzq QadK Qa8.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah QL2 QbX Qrx Qhr Qkf QaM Qcc Qag Qay QhU Qa0 QbJ Qbc QdY QaC Qpq Qb5K Qb5L QmY QId Qcr QIq Qb5J QwM Qb57.
Import Base.
Import panSem.
Import QxL QBg Qbh Qbs Q8G Qb7B Qd6 QaP Qar QaA Qcj Qb9 Qad QsD Qb8r Qb4z QCX Ql7 Qkm Qaq QmF Qcp QY Qae Qfh Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QgV QlZ Qas Qa3 Qef Qeo QdB Qac QU QG QQ QN QT Qaf QJ Qaa Qay2 Qb5C QawC QaI Qakw Qma QbpH QDs Qck Qay3 QaH QbpJ QwU Qbng Qxm QiN QeQ Qt6 QzO Qbnq QaR.
Import panProps.
Import QaQ Qaq QaE3 QaE4 Qbnf Qbng Qbnq QaR QaxY QaW Qfh.
Import list.
Import pan_commonProps.
Import QRu Qd6.
Import lemmas.
Import alignment.
Import Qas3 Qaq Qae Qas QaP QbN Qck QG Qaa Qab Qad QauV QatF QauT Q1f QatE QauI Qdh Q6Y Qb3 QJR QasA QE3 Qaue Qasd Qjw Qxz QdR Qayr QaR QC7 QaW Qa9 QaQ Qbq Qez Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr Qayw QauU QgV QbP Qayu Qib Qd8 QtL Qayy QaA QkS.
Import QeJ QZa Qb66 QawH QiA Qet SiteTracker Qew Qfw.
Import Qb67 Qb68 QfG Qb69 QjH QBG Qb7D QYk Qb7M Qb7N QHb Qb7O Qvx Qb5D QWM QR6 Qa3 QeE QcK Qb7w Qard Qb7A Qag QA6 Qay5 Qb7x Qbh QbF Qcm Qar QbnX Qk4 Qbnb Qf0 Qbnd QaxY Qb7E Ql7 QDs Qbnf Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qac QbJ QbZ Qxp Qa0.
Import FrameIterationWork QfN Qa1.
Import Qba Qde Qa3U QcW QbM QCW.
Import QmY Qa5x Qa2 Qaf ProtectedGlobal Qto QJ.
Import Qb5N QsT Qu4 QwU Qbng Qkm Qpq Qb4z QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import QA1 Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan Qsq QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS Qb5 Qby Qap QlP Qax Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf QaC QHZ Qds QKw QKm QKU Qab QI4 Qxm QEY QaA QbF Qcm Qbs QaR Qb9 Qcp QMj QJS QfS Qi5 QFw QHl QEg QeH Qa7 Qag QMO QaB QDo QNa QAu QHH QyJ QnQ QNo.
Import QeQ QjS QGl QLu QFF Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg Qt6 Qd4 QcC Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL Qjq QzE QNH QkZ Qayf QQE QPd QOu QIX QiN QGS Qawg QIf QtH Qbo QxL Qb4G QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qeo QawU QawK Qfh Qdi QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QbpK Qxq Qb4G Qb4z.
 
Theorem Yh4b {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0:Yeuw s bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0 ->exists hp outer sources,YmL s tx hp log kbuf outer sources/\
(forall ptr,Yf8 sources ptr<->Yf8 prior ptr) /\
(forall row,List.In row sources ->Yau row=32 ->List.In row L) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(Yx row)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) /\
forall h old fresh warm,Ygq s bs pl rows count bo arr tx log builder msg fence first h old fresh warm ->forall row,List.In row sources ->Yau row=32 ->Ybd s h row/\
Yaw(YGq(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row/\
forall b len,YZ row b len ->w2n bs+80<=w2n b.
Proof.
intros(_&_& (hp&outer&sources&Reg&_&_&Dir&_&_&Hist) &_&Lay0&_&Ext&Cv).
exists hp,outer,sources;split;[exact Dir|split;[exact Reg|split;[|split;[intros row I;exact(proj1(Hist row I))|split;[pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&_&Pw) &_);exact Pw|]]]]].
- intros row I Width;destruct(Cv _(proj1(Reg _)(ex_intro _ row(conj I(conj eq_refl Width)))))as(q&J&Addr).
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
destruct(YCS s bs pl rows count bo arr tx log builder msg fence first L q Ext J heap old0 fresh0 warm0 Lay0)as(Rq&_).
assert(q=row)by exact(Ya8 s heap hp q row Rq(proj1(proj1(Rows row I)))Addr);now subst q.
-
intros h old fresh warm Lay row I Width.
destruct Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
assert(Registered:Yf8 prior(Yx row)).
{ apply(proj1(Reg _));exists row;auto. }
destruct(Cv _ Registered)as(q&J&Addr).
destruct(YCS s bs pl rows count bo arr tx log builder msg fence first L q Ext J h old fresh warm Lay)as(Rq&Aq).
pose proof(proj1(proj1(Rows row I)))as R.
assert(q=row)by exact(Ya8 s h hp q row Rq R Addr);subst q.
split;[exact Rq|split;[exact Aq|]].
intros b len Seg;exact(Yf4R s bs pl rows count bo arr tx log builder msg fence first h old fresh warm L row b len Lay Ext(in_or_app _ _ _(or_introl J))Seg).
Qed.
Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
 
End FlooredReturnLive.
End QbpL.
Module QbpM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY Qd6 Qpq QsD Qac Qkm QbpL Qr8 Qxq Qu4 QsT QwU Qb4z Qb4G Qt6 Qar QmY Qae QJ Qag QQ QaA QaI Qaq Qas QbpK QCX.
Open Scope N_scope.
 
Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Variable Good:table_instance ->Prop.
Definition Yh4c(live:state 64 F)(lo:N):=exists L,Ybw live bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\
forall r,List.In r L ->Good r.
Theorem Yh4d(t live:state 64 F)(lo:N):Yh4c live lo ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->exists hp0 outer sources hp old fresh warm,Yo live hp0/\Yia t tx hp0 outer sources/\YhN t hp0 sources(Ydp sources) /\
(forall row,List.In row sources ->Yau row=32 ->Good row) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(Yx row)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) /\
Ygq live bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
forall row,List.In row sources ->Yau row=32 ->lo<=w2n(Yx row) /\
Yaw(YGq(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))row/\
forall b len,YZ row b len ->w2n bs+80<=w2n b.
Proof.
intros(L& (prior& (rn&Nk&Cap&D&Tg& (hp&old&fresh&warm&Lay0) &O&E&Cv) &Fl) &All)Mem Dom Byte Ts.
assert(W:Yeuw live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by exact(conj Nk(conj Cap(conj D(conj Tg(conj Lay0(conj O(conj E Cv))))))).
pose proof W as W2.
destruct(Yh4b live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm W)as(hp0&outer&sources&Dir&Reg&Included&Floor&Pair&Sep).
destruct W2 as(_&_&_&_&Lay&_).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(Kept:forall X:word 64->N->Prop,Yb9 X live t)by(intros X b len a _ _;rewrite Mem;reflexivity).
assert(Snap:Ykd live t tx).
{ split;[exact Dom|split;[exact Byte|split]].
- unfold Yj;rewrite Mem;reflexivity.
- intros hq src _ _;exact(Kept _). }
split;[pose proof Dir as(_&_&_&_&HpL&_);exact HpL|].
split;[exact(YMf live t tx hp0 outer sources(Yh4Z _ _ _ _ _ _ _ Dir)Snap Ts)|].
split;[exact(YgJJ live t hp0 sources _(YgJH live tx hp0 log kbuf outer sources _ Dir(fun row I B b len S=>ex_intro _ row(conj I(conj B S))))Dom Byte(Kept _))|].
split;[intros r I B;exact(All r(Included r I B))|].
split;[exact Floor|split;[exact Pair|split;[exact Lay|]]].
intros row I B;destruct(Sep hp old fresh warm Lay row I B)as(_&A&Lo);split;[|exact(conj A Lo)].
apply Fl;apply(proj1(Reg _));exists row;auto.
Qed.
Lemma Yh4e(t:state 64 F) (lo:BinNums.N):
(Yh4c t lo \/exists ep fin,mapped ep/\Yh4c ep lo/\evaluate(Yo9,ep)=(None,fin) /\Yl t=Yl fin) ->exists live:state 64 F,Yh4c live lo/\memory t=memory live/\memaddrs t=memaddrs live/\be t=be live/\
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals live)(strlit "heap_ptr").
Proof.
intros[Pt|(ep&fin&Me&Pe&RunR&E)];[exists t;split;[exact Pt|split;[reflexivity|split;[reflexivity|split;reflexivity]]]|exists ep;split;[exact Pe|]].
destruct(evaluate_invariants _ _ _ _ RunR)as(Dom&_&Byte&_).
assert(KK:keeps_key(strlit "heap_ptr")(fun _=>false)Yo9=true)by reflexivity.
assert(Hk:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(Yar(strlit "heap_ptr")(fun _=>false)_(Yo9,ep)(proj1 Me)KK _ _ RunR).
apply forallb_forall;intros item _;reflexivity. }
split;[exact(eq_trans(f_equal(@memory 64 F)E)(YOc _ _ RunR))|split;[|split]].
- refine(eq_trans(f_equal(@memaddrs 64 F)E)_);first[exact Dom|exact(eq_sym Dom)].
- refine(eq_trans(f_equal(@be 64 F)E)_);first[exact Byte|exact(eq_sym Byte)].
- exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))(f_equal(@globals 64 F)E))Hk).
Qed.
End FlooredReturnLive.
End QbpM.
Module QbpN.
Import Qce Qah QbV QbQH QbQI QbQG QbQN Q0s Qb8j Qb4L Qb8I QXS Qb6.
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
Import QN QQ Qwc Qar QT Qcv QoF Qdv.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaR QbQv Qdb QY Qqz Qp6 QaD QbR0 Qac QJ QFz QcR Qhr FrameIterationWork QdY QwM Qcr QU QhU.
Import QbRA Qyq QbVo Qbak Qbal Qbav Qoc QbRF QoU Qb5S QHf Qb5 QcZ Qxb QaP QoT QaA QbVq QbpB QbpG QbpA Qxf QfM QcI Qaq Qbx QaK QcM Qab Qa1 Qaa Qba Qcg Qat.
Import QbpM Qas Q0x Qag Qpq Qdv QmY Qjp QbP.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,YaC last ws item ->Yaw(YZ row)item.
Lemma Yh4f {F}(s t last:state 64 F)ws item kb bs pl rows n bo arr tx log buf msg fence first:mapped s ->evaluate(Yo9,s)=(None,t) ->Yl last=Yl t ->YbG s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YaC last ws item.
Proof.
intros M Run E Prefix.
pose proof(eq_trans(f_equal(@memory 64 F)E)(YOc s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k Yl2 \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yar k(fun _=>false)_(Yo9,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)Yo9=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(proj1(YxV ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix)).
- exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
- exact(eq_trans(f_equal(@be 64 F)E)B).
- intros a _;now rewrite Mem.
Qed.
Section Exit.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Layout:= (fun x kb=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Theorem Yh4g endrun tailfin ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->Yl tailfin=Yl endrun ->lower<=clock endrun ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->G x/\Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x/\exists kb,Layout x kb) ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->forall ws item,YaC x ws item ->forall b len,YdF msg item b len ->YV b len packet 96) ->Yh4E tailfin bs pl rows n bo arr tx log buf msg fence first packet/\
exists ep fin,mapped ep/\
Yh4c bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\
evaluate(Yo9,ep)=(None,fin) /\Yl tailfin=Yl fin.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready Away.
destruct(Yh4W head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live&kb&Cx).
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)mid).
{ eapply YxU;[exact Frame|exact Live]. }
pose proof(Yjj start x mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Cx)as Cm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
destruct(YgXg start mid ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
M Low Before After Addr Epi High Pass Pres Cm)as(Ce&ws&item&Old&New&Loc).
pose proof(YQ _ _ _ _ Epi M)as Me.
split.
2:{ exists ep,fin;split;[exact Me|split;[|exact(conj Root(eq_trans Exit End))]].
destruct Ce as(w&q&L&_&_&_&_&Prefix&Gap&Rows).
exists L;split;[exact Rows|].
intros r I w' q' Fresh.
pose proof(Yh4f ep fin tailfin w q kb bs pl rows n bo arr tx log buf msg fence first
Me Root(eq_trans Exit End)Prefix)as Here.
destruct(live_cache_unique tailfin w q w' q' Here Fresh)as(-> & ->).
intros p l c m S T;apply(Gap p l c m);[|exact T].
do 7 right;exists r;exact(conj I S). }
apply(Yh4H ep fin tailfin bs pl rows n bo arr tx log buf msg fence first packet(YQ _ _ _ _ Epi M)Root(eq_trans Exit End)).
destruct Ce as(w&q&_&_&PW&Placed&Location&Prefix&_).
destruct(live_cache_unique ep ws item w q New(proj1 Prefix))as(-> & ->).
exists ws,item,kb;refine(conj PW(conj Prefix(conj Placed(conj Loc _)))).
apply(Away x Pr On ltac:(lia)ws item).
change(YaC(Yl x)ws item);rewrite<-Frame;exact Old.
Qed.
End Exit.
End QbpN.
Module QbpO.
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
Import Qauw Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X.
 
Theorem Yh4h {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YkN,s)=(Some(panSem.Return rv),t) ->YaT t bs tx msg fence first owns/\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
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
- refine(YewH s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ _ Owned ltac:(lia)Low End Keep).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+exact(YbI(QbP.Yag true)_(Ybx _ 5)YkN ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
Qed.
End QbpO.
Module QbpP.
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
Import Qav8 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO.
 
Theorem Yh4i {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->YBS false s s t(ValWord child) \/exists raised dispatch ended val finish,
(reached Yay s YaI dispatch/\
evaluate(YaI,dispatch)=(Ydy raised val,ended) /\Yl finish=Yl ended/\
YBS raised s finish t(ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yj dispatch child 112=Word msg/\
YfZ dispatch msg bs/\Ydf dispatch child msg/\
Ya1 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT dispatch bs tx msg fence first owns/\
YnO dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\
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
pose proof(YewC s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(Yag false))Globals)
(f_equal(fun g=>FLOOKUP g(Yag true))Globals))as Kept.
destruct(@YewE F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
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
End QbpP.
Module QbpQ.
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
Import Qav2 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP.
 
Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YGu Yll)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
End QbpQ.
Module QbpR.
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
Import Q7d Qb4m Qb4k Qb4T Qb4n Qb4N.
 
Theorem Yh4j input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)first/\
Yl first=Yl b/\(first=sys \/Y2L YkW b YoZ first sys) /\
YFw first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\
YHA first bs pl rows n bo arr/\
YeuX first bs arr/\builder_indices_apart first/\
exists hp directory parts buf,YeuZ first hp parts(fun _=>False)(fun _ _ _ _=>False) /\
YcM first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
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
destruct(Yeub first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front&directory&last&buf&Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
split;[exact(proj1(YeuY first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
split;[exact(proj2(YeuY first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
exists front,directory,(Q44.Y5p directory last front),buf;exact Catalog.
Qed.
End QbpR.
Module QbpS.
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
Import QavE Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X.
 
Theorem Yh4k {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in
let addr:=YE bs in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
YnO t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
pose proof(YeuF s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Yd0S en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YeuG en fin bs pl rows n bo arr tx log buf cell directory floor
false row(Yx item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya1(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YeuF fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End QbpS.
Module QbpT.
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
Import QFP Qb4Z Qb5U Qb5W Qb5X Qb5Y.
Definition Yh4l:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example handler_catalog_keys_pair:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)Yh4l=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh4m {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjR s child ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeFq s t child rec ret hp Yh4l handler_catalog_keys_pair
ltac:(intros k I;cbn[YdAE Yh4l List.In List.map]in*;tauto)M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame&Keys).
apply(YewI s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QbpT.
Module QbpU.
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
Import Qavt Qb4Z Qb5U Qb5W Qb5X Qb5Y.
Theorem Yh4n input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkG "frame_start")Yce u prepared s ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->globals u=globals s/\
YaT u bs tx msg fence first owns/\
YnO u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeHd input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl&Frame).
split;[exact Gl|].
exact(YewI s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(Yag false))Gl)
(f_equal(fun g=>FLOOKUP g(Yag true))Gl)).
Qed.
End QbpU.
Module QbpV.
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
Import QavV Qb4Z Qb5U Qb5W Qb5X Qb5Y.
Definition Yh4o:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example cleanup_checks_catalog_pair:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)Yh4o=true.
Proof. vm_compute;reflexivity. Qed.
End QbpV.
Module QbpW.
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
Import QavI Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Theorem Yh4p {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yd8L fee,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YeuS s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbpW.
Module QbpX.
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
Import QavO Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpS Qb5V QbpT QbpU QbpV QbpW Qb5Y.
 
Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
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
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaI en p s ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k depth)p(Check k In)s t _(YP _ _(proj1 M)_ _ At)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YewJ s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem Yh4q(s t:state 64 F):reached YaI en Yoa s ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yoa,s)=(None,t) ->YaT t bs tx msg fence first owns/\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd8s en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem Yh4r(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaI en ->reached YaI en YfD s ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaT t bs tx msg fence first owns/\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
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
End QbpX.
Module QbpY.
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
Import QavF Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpS Qb5V QbpT QbpU QbpV QbpW Qb5Y QbpX.
 
Lemma Yh4s {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in
let key:=YE bs in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n key)52 ->Ya1 t bs pl rows n bo arr tx log builder/\
YnO t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
split;[exact(Yeu2 s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Full)as(sitem&SName&_&SOrder&SReady&_).
refine(Yeu9 s t hp hp directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _ SName ltac:(now rewrite Globals)SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Yde s hp item b len Ready Seg)as(L&H).
apply Around;right;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes sitem)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Yde s hp sitem b len SReady Seg)as(L&H).
apply Around;right;lia. }
Qed.
Theorem Yh4t input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_code)s ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
- exact(Yh4s s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yh4s s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Yh4k u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YQ _ _ _ _ Mark Mu)as Mm.
exact(Yh4s mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End QbpY.
Module QbpZ.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsO QsG Qez QtD Qm0 Qd8 QdW Qdh Qfd Qig QbP Qb1 Qar Qas Qaq Qa3 Qae Qad Qcz Qgc Qgn Qcy QCn Qog Qan Qaj Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qag.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb4Q QavB Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpS Qb5V QbpT QbpU QbpV QbpW Qb5Y QbpX.
 
Theorem Yh4u input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->YnO en bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YnO last bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
pose proof(YeuB input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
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
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Group)as(sitem&SName&_&_&SReady&SApart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
assert(SameNameS:FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true)).
{ exact(Yar _ _(proj1 witness_preserves_storage_index)(after_block_read,en)Code(proj2 witness_preserves_storage_index)_ _ Run). }
refine(Yeu9 en last hp top directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name SameName Ready _ SName SameNameS SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yhi _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL en last hp top _ _ _(table_lanes sitem)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yhi _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(SApart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
Qed.
End QbpZ.
Module Qbpa.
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
Import QavA Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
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
Theorem Yh4v ceiling(s t:state 64 F)addr rv:mapped s ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YewE bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(YewF bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(YewG bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)s t addr rv).
Qed.
End OwnedAccountLookup.
End Qbpa.
Module Qbpb.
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
Import QavC Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpa.
 
Theorem Yh4w input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(Yh4v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yoe en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd8Z input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yh4u input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qbpb.
Module Qbpc.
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
Import QavD Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Theorem Yh4x input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yi guestFn_get_account)s ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YewE HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yv1 in Run,Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(Yh4w input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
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
destruct(Ygrl start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YHE b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeuS b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End Qbpc.
Module Qbpd.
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
Import QavG Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Theorem Yh4y input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
(forall a,Ykz dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YTl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YewE HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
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
{ apply(Yh4x input ctxt s0 k out sys account_entry mid addr lower a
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
pose proof(Yh4t input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd9W input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YeuF post t bs pl rows count bo arr tx log buf cell directory floor ceiling(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qbpd.
Module Qbpe.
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
Import QavK Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Example warm_catalog_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YeGh)(functions guestAst) &&keeps_key k YeGh delegated_warm)
[strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh4z {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->ceiling<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaT t bs tx msg fence first owns/\
YnO t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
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
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads)b len D);lia|exact C]. }
destruct(proj1 Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(YfL s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yhi _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2(proj1 Reads)item Index Ready b len S);lia|exact C]. }
destruct(proj1(proj2 Ix)hp old fresh Hp Bo Tx Group)as(sitem&SIndex&SWidth&SOrder&SReady&SApart&SScratch&SSeparated).
assert(SIndexName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Names;right;right;left;reflexivity).
assert(SIndexReady:YaB t top sitem).
{ pose proof SReady as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(YfL s t hp top _ _ _(table_lanes sitem)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yhi _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2 Reads sitem SIndex SReady b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Yps s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+refine(conj _(conj _ _));[intros high post fresh' H' B' T' G'..|].
3:{ exact(Yety s t item sitem hp hp top top(proj2(proj2 Ix))Index Ready SIndex SReady IndexName SIndexName IndexReady SIndexReady). }
all:unfold Yo in H';unfold Yo in Top;rewrite Top in H';injection H' as<-;destruct(Yp3 t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
*exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
*exists sitem;split;[now rewrite SIndexName|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(Yeu9 s t hp top directory segments segments records zones ceiling item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex SIndexName SReady SIndexReady).
Qed.
End Qbpe.
Module Qbpf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QavH Qez Qb1 Qar Qtx QtD QaH QZ Qky Qap Qbl QbP QKN Q9b QWJ QacH QacB Qac1 QbF Qjz Qac6 Qt4 Qbb Qac Qaa QJ Qaf QQ QG QN QT QavL Qc0 Qb3 QaA QY Qae Qad QQw Qbf QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QavM Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Definition Yh50 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Ywu s Yfl gate/\Yl t=Yl ended/\
Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\
YaT gate bs tx msg fence first owns/\
evaluate(Yfl,gate)=(Ydy raised rv,ended) /\
((raised=false/\Yd8k gate ended gate false rv/\
Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/exists end_arm key stop copied last,reached Yfl gate Ykt copied/\
evaluate(Ykt,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\
w2n key+24<=w2n stop/\
YaT copied bs tx msg fence first(Yah owns key stop) /\
Ya1 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan copied msg 152 first/\Ydf copied child msg/\Yd8k gate ended end_arm raised rv/\
(raised=false ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\
Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\
YaT warmed bs tx msg fence first(Yah owns key stop) /\
YnO warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
End Qbpf.
Module Qbpg.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QavM QacC Q5P Qt4 QtD Qtx QaA Qb1 Qar Qc0 QacU Qae Qad QG Qab QQ QN QT Qaf QJ Qah Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Import QavR Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpf.
 
Theorem Yh51 {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Yh50 s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->YaT t bs tx msg fence first owns/\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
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
pose proof(proj2(YeuS copied last h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(YeuF last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End Qbpg.
Module Qbph.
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
Import QavD QavF QtD QTi Qa6 QZC Qga Qavn QE9 Qob QrH Qbv QavC Qtx Qqq Qfc QD1 Qav QAI Qbo QbJ QgG Qavm QFo QavA QavB QaA QacU QQD Qez QsO QsG Qd8 QdW Qdh Qb1 Qig Qfd Qaz Qcy QuU QbT Qaj Qan Qcz Qai QaB Qaf Qab Qaa Qb2 Qavl Qave Qgc Qgn QaM Qbs Qcm QaZ Qar QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qavo Qavn Qavm QE9 Qcm Qbs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
 
Theorem Yh52 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YE bs in mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,Ydo(Ybq bs pl rows n log bo arr builder tx)tx base bytes ->YB base bytes a ->
(w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y4O entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd7r u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a Region Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End Qbph.
Module Qbpi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacA QavI QavK QtD Qtx QaA Qc0 QacU Qar Qap QaH QWJ Qt4 Qez Qae Qb3 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QavL Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Parameters.
Import Qaq Qap QJ0 QZ QbpW Qbpe QaiW Qac7 Q68.
 
Lemma Yh53 {F}(s:state 64 F)bs tx msg fence first owns child a off:YaT s bs tx msg fence first owns ->YH child ->YB tx 72 a ->off<=280 ->a<>(child+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(Lo&Hi&_)(In1&In2)Off Eq.
apply(f_equal w2n)in Eq;pose proof YeVS;change scratchEnd with 2965299200 in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbpi.
Module Qbpj.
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
Import QavG QFo QtD Qac6 QacH QCe QWJ Qt4 QaA QbF Qar Qc0 Qb3 Qaz Qga Qa6 QbT Qaj QaV QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan QavN Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpd.
Import words.
Import QavM QavN QavO QavH QZ8 QacB Qac1 Qac6 QWJ QbY Qbl Qga Qjz QaA Qc0 QbF Qar Qa6 Qaz QbT Qaj Qav QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavP Qb4N Qb4U Qb4V Qb4Y Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpf Qbph Qaq Qap QJ0 QZ Qbpi QFo Qad QtD Qb4Z Qcm Qbs QacW QacE Q5P.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
 
Lemma Yh54 {F}(s:state 64 F)bs tx msg fence first owns a off:YaT s bs tx msg fence first owns ->YB tx 72 a ->off<=176 ->w2n a<scratchStart/\a<>(msg+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(In1&In2)Off.
pose proof YeVS;pose proof(w2n_lt(Yz:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
Qed.
Lemma Yh55 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp&segs&recs&zns&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End Qbpj.
Module Qbpk.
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
Import QmA Qby QZ Qc0 QavU Q9b QKN QacC QacB Qt4 Qjz QavH QY Qae Qaq.
Lemma Yh56 {F}(s t:state 64 F)msg:
(forall i:N,152<=i<=160 ->Yj t msg i=Yj s msg i) ->Yby s msg ->Yby t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(Yj t msg 152)) /\w2n(theWord(Yj t msg 152))+88<=w2n(theWord(Yj t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.
Lemma Yh57 {F}(s t:state 64 F)rv bs tx msg fence first owns:mapped s ->Ya s(strlit "msg")msg ->YaT s bs tx msg fence first owns ->evaluate(Ywu,s)=(Ydy true rv,t) ->Yby s msg ->Yby t msg.
Proof.
intros M Msg Group Run Order.
destruct(Yd8E _ s s t msg rv(proj1 M)(reached_root Yd4B s)Msg Run)as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaT gate bs tx msg fence first owns).
{ change(YaT(Yl gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(YHv gate ended true rv bs tx msg fence first owns Mg Gate Eval)as[(Bad&_)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Ykt,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd8o copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
change(Yby(Yl t)msg);rewrite Exit,End.
refine(Yh56 gate last msg _ _).
- intros i R;unfold Yj;rewrite Memory;apply Keep;left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- change(Yby(Yl gate)msg);now rewrite Frame.
Qed.
Lemma Yh58 {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->YaT h bs tx msg fence first owns ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->Yby h msg ->Yby t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(YeGx start h t lower child msg rv[]eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_&Words).
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
change(w2n hp<=scratchStart)in Hi.
apply Yh56;intros i R;unfold Yj;apply Words.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbpk.
Module Qbpl.
Import Qbpk QmA.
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
Import Qb4r Qb4x Qb4c Qaq.
Local Opaque evaluate Yh guestAst.
Local Abbreviation ext:= (Yi guestFn_ext_code_of).
Import QavH Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpd.
 
 
Theorem Yh59 input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->exists post last YIG,reached YaI s Ywu post/\
evaluate(Ywu,post)=(Ydy raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan post msg 152 first/\Ydf post child msg/\
YaT post bs tx msg fence first owns/\
(Yby s msg ->Yby post msg) /\
(forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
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
assert(Before:YnO ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YeuF s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(Yh4y input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaT post bs tx msg fence first owns).
{ change(YaT(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yoe post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YeuF ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(TxRecip:forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yoe ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(YeuD _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(Yeus input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd D Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt
Base Front Lo ltac:(lia)Addr U P Call Cut)as(_&TxK).
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YB tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykz s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Yby s msg ->Yby post msg).
{ apply Yh56;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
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
End Qbpl.
Module Qbpm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacA QavI QavK QtD Qtx QaA Qc0 QacU Qar Qap QaH QWJ Qt4 Qez Qae Qb3 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QavL Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Parameters.
Import Qbpi Qb4c Qb4e Qb4x QavJ Qa9 QaW QaA Qbq Qas QaQ Qbd Qaq Qap QJ0 QZ QbpW Qbpe QaiW Qac7 Q68.
 
Theorem Yh5A {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaT copied bs tx msg fence first owns ->YnO copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
YnO warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Yoe copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd8h copied last child first key bs tx msg fence first owns(fun s=>YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(YeuS copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(Yh4p s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh53 s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|exact(Yh53 s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(YeuR s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(Yeur s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(YeuR s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(Yeur s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(Yh4z s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd8N s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(Yeur s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeGg s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybn s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yx q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybn s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yj s msg 152=Word(Yx w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yx q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(YeuL _ _(Yx q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End Qbpm.
Module Qbpn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QavH Qez Qb1 Qar Qtx QtD QaH QZ Qky Qap Qbl QbP QKN Q9b QWJ QacH QacB Qac1 QbF Qjz Qac6 Qt4 Qbb Qac Qaa QJ Qaf QQ QG QN QT QavL Qc0 Qb3 QaA QY Qae Qad QQw Qbf QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QavM Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Qbpf Qbpi Qbpm Qb4c Qb4x Qaq.
 
Definition Yh5B {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Ywu s Yfl gate/\(forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yl t=Yl ended/\
Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\
YaT gate bs tx msg fence first owns/\
evaluate(Yfl,gate)=(Ydy raised rv,ended) /\
((raised=false/\Yd8k gate ended gate false rv/\
Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/exists end_arm key stop copied last,reached Yfl gate Ykt copied/\(forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(Ykt,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\
w2n key+24<=w2n stop/\
YaT copied bs tx msg fence first(Yah owns key stop) /\
Ya1 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan copied msg 152 first/\Ydf copied child msg/\Yd8k gate ended end_arm raised rv/\
(raised=false ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\
Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\
YaT warmed bs tx msg fence first(Yah owns key stop) /\
YnO warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).
Theorem Yh5C {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydf s child msg ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YaT s bs tx msg fence first owns ->evaluate(Ywu,s)=(Ydy raised rv,t) ->Yh5B s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold Yh5B.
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
pose proof(YeuF s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydf gate child msg).
{ change(Ydf(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaT gate bs tx msg fence first owns)by(change(YaT(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a)by(intros a _;change(memory(Yl gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YHv gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQw.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeuS gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKL gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(Yeup gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(Yh5A copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrX hp stop owns Al Room).
Qed.
End Qbpn.
Module Qbpo.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import QgH Qaq Qc0 Qa9 Qf6 Qas QaW.
 
Theorem Yh5D {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall row' tab' x,List.In row' tx_rows ->Yj s tx(record_offset row')=Word tab' ->tab'<>tab ->YB tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczR s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YB b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->Yj s tx(record_offset row')=Word tab' ->tab'<>tab ->YB tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(Ybn s tx tx_rows fresh row' Tx InR)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset row')=Word(Yx q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(Yx q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczr s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwN;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnI s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(Yczx pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Yczy(old++fresh)warm _ Same)as(both&warm' &NewList&BothSame&WarmSame).
destruct(Yczy old fresh _ BothSame)as(old' &fresh' &MidList&OldSame&TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Yczz t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YiG _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Yczz t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Yczz t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
*rewrite<-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qbpo.
Module Qbpp.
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
Import Qaux Qbpo Qb4c Qb4b QgH Qaq Qb1 Qa9 QaW Qbd.
 
Lemma Yh5E {F}(s:state 64 F)bs pl rows n bo arr tx log builder row j a b:Ya1 s bs pl rows n bo arr tx log builder ->List.In row(block_rows++[YaF]) ->List.In j[16;32;48;64;24;56] ->Yj s bs(record_offset row)=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&Bl&Tx&Unique&_)Ir Ij Ga Gb Eq;subst b.
destruct(Ybn s bs _ old row Bl Ir)as(xs&q&ys&Eq1& ((_&Gq) &_)).
destruct(journal_row j Ij)as(r&Itx&Or).
destruct(Ybn s tx tx_rows fresh r Tx Itx)as(xs' &q' &ys' &Eq2& ((_&Gq') &_)).
change(Yj s bs(record_offset row)=Word(Yx q))in Gq.
change(Yj s tx(record_offset r)=Word(Yx q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(YeuL _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem Yh5F {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in
let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaF]else tx_rows) ->Yj s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
(block=false ->List.In(record_offset row)[8;40]) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Mark Run.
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
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a)).
{ destruct block.
- destruct(Yh5D s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(Yh5E s bs pl rows n bo arr tx log builder row j _ _ Active Member Ij Slot Gj eq_refl).
- destruct(Yh5D s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(YeuJ s bs pl rows n bo arr tx log builder(record_offset row)j _ _ Active(Mark eq_refl)Ij Slot Gj eq_refl). }
destruct(Updated)as(Tables&Words&Hd).
split;[exact Tables|].
refine(conj _(conj Words Hd)).
exact(proj1(YeFv s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run)).
Qed.
End Qbpp.
Module Qbpq.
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
Import QFo Qavk Qbpp Qb4c.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
 
Theorem Yh5G ceiling(s t:state 64 F)addr:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->CBefore ceiling t/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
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
destruct(Yh5F ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yx item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun _=>or_introl eq_refl)Body)as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yl ent)tx a);rewrite En;exact Ha).
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem Yh5H ceiling(s t:state 64 F)addr ret:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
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
destruct(Yh5F ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaF(Yx item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun E=>False_ind _(Bool.diff_true_false E))Body)as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yl ent)tx a);rewrite En;exact Ha).
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qbpq.
Module Qbpr.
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
Import QavA Qavk Qaq Qbpq Qb4c Qb4x Qavl.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
 
Theorem Yh5I ceiling(s t:state 64 F)addr rv:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->CBefore ceiling last/\forall a,YB tx 72 a \/journal_header en tx a ->memory last a=memory en a) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t/\forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros M Cat Q Addr Witness Run.
pose proof Cat as((hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_) &_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxOwned:owns tx 72)by(apply Cover;left;right;auto).
set(P:=fun u:state 64 F=>forall a,YB tx 72 a \/journal_header s tx a ->memory u a=memory s a).
assert(Lift:forall u a,P u ->journal_header s tx a ->journal_header u tx a)by(intros u a Pu Ha;exact(Yeur u s tx a Fit(fun b B=>Pu b(or_introl B))Ha)).
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u/\ P u)_ _ _ s t addr rv M(conj Cat(fun _ _=>eq_refl))Q Addr _ Run).
- intros u v Frame[Cu Pu];split;[exact(YEm bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
intros a A;change(memory(Yl v)a=memory s a);rewrite Frame;exact(Pu a A).
- intros u v key Mu[Cu Pu]Query Key Mark.
destruct(Yh5G bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v key r Mu[Cu Pu]Query Key Mark.
destruct(Yh5H bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v r Here[Cu Pu]End Time;destruct(Witness u v r Here Cu End Time)as(Cv&Keep).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep a(or_introl In))(Pu a(or_introl In)))|exact(eq_trans(Keep a(or_intror(Lift u a Pu Ha)))(Pu a(or_intror Ha)))]].
Qed.
End OwnedAccountLookup.
End Qbpr.
Module Qbps.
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
Import QavD QavF QtD QTi Qa6 QZC Qga Qavn QE9 Qob QrH Qbv QavC Qtx Qqq Qfc QD1 Qav QAI Qbo QbJ QgG Qavm QFo QavA QavB QaA QacU QQD Qez QsO QsG Qd8 QdW Qdh Qb1 Qig Qfd Qaz Qcy QuU QbT Qaj Qan Qcz Qai QaB Qaf Qab Qaa Qb2 Qavl Qave Qgc Qgn QaM Qbs Qcm QaZ Qar QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW QeK Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN Q8C Qb1 Qaz QA4 Qbph Qbpr Qb4s QgJ QZ Qaq Qb4r Qb4x Qb4c Qb4d Qae Qavo Qavn Qavm QE9 Qcm Qbs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
 
Theorem Yh5J input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(Yh5I bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yoe en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(YaE _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof(Yoe en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as GroupA.
intros a[In|Ha].
- exact(Yeuh input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(Yn _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a In).
- exact(Yeuq input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(Yn _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a Ha). }
split.
- exact(Yd8Z input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeGX input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem Yh5K input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yi guestFn_get_account)s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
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
assert(Zw:Catalog z/\forall a,YB tx 72 a \/journal_header s tx a ->memory z a=memory s a).
{ apply(Yh5J input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\(forall a,YB tx 72 a \/journal_header s tx a ->memory mid a=memory b a) ->Catalog t/\forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
intros a Sa;change(memory(Yl t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite(Keep a Sa);exact(Saved a Sa). }
apply Lift.
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B(fun _ _=>eq_refl))].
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
2:{ assert(FitB:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
intros a[In|Ha];apply Keep;[destruct In;lia|].
destruct(Yeup b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)a Group(Yeur b s tx a FitB(fun c C0=>Saved c(or_introl C0))Ha))as(h1&H1&_&Hi1).
unfold Qae.Yo in Ptr,H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
split.
- exact(YHE b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeFi b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem Yh5L {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,journal_header s tx a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run a Ha.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y4O entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yeui u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep&Hd).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
destruct Ha as(j&tb&Ij&Gj&Ca).
destruct(YeuP s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1&_&Lo1&Hi1&Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep;unfold YV in Sep.
pose proof G as(hg&og&fg&Hg&_&_&_&TxG&_).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(MemS:forall x,(w2n x+8<=w2n buf \/w2n buf+52<=w2n x) ->memory z x=memory s x).
{ intros x X;rewrite(Around x X);exact(f_equal(fun pair=>fst pair x)Before). }
assert(Gju:Yj u tx j=Word tb).
{ unfold Yj in*;change(memory z(tx+n2w j)%w=Word tb);rewrite MemS;[exact Gj|right;rewrite Yq by(pose proof(w2n_lt hg);lia);unfold buf in*;lia]. }
rewrite Mem,(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
change(memory z a=memory s a);apply MemS;unfold buf in*;destruct Ca,Sep;[right|left];lia.
Qed.
Theorem Yh5M input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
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
assert(MidWord:Catalog mid/\forall a,YB tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yh5K input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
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
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YE bs))by lia.
assert(BkHi:w2n(YE bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0)by(right;destruct In;lia).
exact(Yh52 code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yh5L code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(Yeur code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End Qbps.
Module Qbpt.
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
Import QavG QFo QtD Qac6 QacH QCe QWJ Qt4 QaA QbF Qar Qc0 Qb3 Qaz Qga Qa6 QbT Qaj QaV QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan QavN Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpd.
Import words.
Import QavM QavN QavO QavH QZ8 QacB Qac1 Qac6 QWJ QbY Qbl Qga Qjz QaA Qc0 QbF Qar Qa6 Qaz QbT Qaj Qav QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavP Qb4N Qb4U Qb4V Qb4Y Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpf Qbpj Qbps Qb4c Qbph Qaq Qap QJ0 QZ Qbpi QFo Qad QtD Qb4Z Qcm Qbs QacW QacE Q5P.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
 
Theorem Yh5N input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yah base key stop in
YTl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\
evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YTl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\
(forall a,YB tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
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
pose proof(YewE bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(Yh4y input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
assert(TxEf:forall a0,YB tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh5M input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yh55 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YewE bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End Qbpt.
Module Qbpu.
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
Import QavG QFo QtD Qac6 QacH QCe QWJ Qt4 QaA QbF Qar Qc0 Qb3 Qaz Qga Qa6 QbT Qaj QaV QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan QavN Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpd.
Import words.
Import QavM QavN QavO QavH QZ8 QacB Qac1 Qac6 QWJ QbY Qbl Qga Qjz QaA Qc0 QbF Qar Qa6 Qaz QbT Qaj Qav QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavP Qb4N Qb4U Qb4V Qb4Y Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpf Qbpt Qbpn Qb4y Qb4e Qbpj Qbps Qb4c Qbph Qaq Qap QJ0 QZ Qbpi QFo Qad QtD Qb4Z Qcm Qbs QacW QacE Q5P.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
 
Theorem Yh5O input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Ywu post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yj dispatch child 112=Word msg ->evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yh5B post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaT ended bs tx msg fence first base/\
YnO ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YJ0 post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaI dispatch YfD s ->YaT s bs tx msg fence first base ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YfD,s)=(Some(panSem.Return rv),last) ->YaT ended bs tx msg fence first base/\
YnO ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YJ0 s ended tx).
{ intros s At Tables Catalog Final.
destruct(Yh4r dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaT(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YeuF last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh54 s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh54 s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(YeuQ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YSe start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)|
(end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YJ1 post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yh5N input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yh4q dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YJ0 done_ tail tx).
{ intros a H0.
pose proof(YAY done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh54 done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YeuQ done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh53 done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YeuR done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaT(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAY tail bs tx msg fence first owns base Cover AfterTables).
+exact(YeuF tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YJ1 post gate ended tx Fit TxGate(YJ1 gate copied ended tx Fit TxCopied(YJ1 copied warmed ended tx Fit TxWarm(YJ1 warmed done_ ended tx Fit TxDone(YJ1 done_ tail ended tx Fit TxTail(YJ1 tail end_arm ended tx Fit(Yeut tail end_arm tx Frame)K1)))))).
Qed.
End Qbpu.
Module Qbpv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QavM QacC Q5P Qt4 QtD Qtx QaA Qb1 Qar Qc0 QacU Qae Qad QG Qab QQ QN QT Qaf QJ Qah Qac Qaa QavR Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV Qbpf.
Import Parameters.
Import QavT QavU Qauu QtD Qtx QaA Qb1 Qar QbP Qai QaF QadM Qdj QBZ Qad Qae Qap QZ Qc0 Qa2 ProtectedGlobal Qag QU QG QQ Qab QN QT Qaf QJ Qac Qaa.
Import QavV Qb4Z Qb5U Qb5W Qb5X Qb5Y.
Import words alignment.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QavG QacH QCe Qt4 Qb3.
Import QavM QavN QavO QavH QZ8 QacB Qac1 Qac6 QWJ QbY Qbl Qga Qjz QaA Qc0 QbF Qar Qa6 Qaz QbT Qaj Qav QY Qan Qai QaB QaV Qac Qab QN QT QJ Qaf QQ QG Qaa QU QavP Qb4N Qb4U Qb4V Qb4Y Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbig QbpS Qb5V Qb5Y QbpT QbpU Qbpf Qbph Qaq Qap QJ0 QZ Qbpi QFo Qad QtD Qb4Z Qcm Qbs QacW QacE Q5P Qbpg QbpV Qbpj QavU Qbpn Qb4y Qb4e Qb4c.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Yh5P {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:Yh5B s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->Yh50 s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros(gate&ended&Here&_&Exit&Name&First&Warm&Guard&Cases).
exists gate,ended;refine(conj Here(conj Exit(conj Name(conj First(conj Warm(conj Guard _)))))).
destruct Cases as[L|(end_arm&key&stop&copied&last&At&_&Tail&End&Addr&Al&Room&Group&Block&Catalog&Slot&Handle&Back&W)];[left;exact L|right].
exists end_arm,key,stop,copied,last.
refine(conj At(conj Tail(conj End(conj Addr(conj Al(conj Room(conj Group(conj Block(conj Catalog(conj Slot(conj Handle(conj Back _)))))))))))).
intro Normal;destruct(W Normal)as(warmed&fin&R&E&Fr&K&T&C&_).
exists warmed,fin;exact(conj R(conj E(conj Fr(conj K(conj T C))))).
Qed.
Theorem Yh5Q {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Yh5B s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
(YaT t bs tx msg fence first owns/\ YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ YJ0 s t tx.
Proof.
intros Cover M Copy.
split;[exact(Yh51 s t rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
Cover M(Yh5P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy))|].
destruct Copy as(gate&ended&Here&TxGate&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&TxCopied&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Ykt,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd8o copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Warm as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(YJ1 s gate t tx Fit TxGate(YJ1 gate copied t tx Fit TxCopied(YJ1 copied last t tx Fit(Yeuu copied last tx Memory)_))).
exact(Yeut last t tx(eq_trans Exit End)).
Qed.
Theorem Yh5R {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->YaT h bs tx msg fence first owns ->YnO h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->YaT t bs tx msg fence first owns/\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YJ0 h t tx.
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeGw start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(YeGx start h t lower child msg rv Yh4o cleanup_checks_catalog_pair
M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|intros a[In|Ha];[destruct(Yh54 h bs tx msg fence first owns a 48 Group In ltac:(lia))as(Lo&Ne);exact(Words a Lo Ne)|]].
2:{ destruct(YeuQ h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Ha)as(Sc&Nm).
exact(Words a ltac:(lia)(Nm 48 ltac:(lia))). }
refine(YewJ h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) (Keys _ ltac:(right;right;right;now left))_).
intros a Older Away;apply Words.
+change(w2n hp<=scratchStart)in Hi;lia.
+intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbpv.
Module Qbpw.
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
Import Qavz Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbpf Qbpg Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Qaq Qc2 Qbpj Qbpl Qbpn Qbpu Qbpv Qb4y Qb4c.
 
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->YJ0 m x tx.
End Qbpw.
Module Qbpx.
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
Import Qav2 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP.
 
Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YGu Yll)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaq Qc2.
 
End Qbpx.
Module Qbpy.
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
Import Qav2 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP.
 
Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YGu Yll)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb4x Qb4c Qae Qaq Qc2 Qbpx.
 
End Qbpy.
Module Qbpz.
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
Import QnD Qob QCi Qca Qez Qb1 Qar Qahn QGu QiH Qc2 Qwr Qfc Qauz Qav0 QaZ Qan QbT QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qav QrH Qa6 Qcy Qr7 QtA Qaz3 Qaz6 Qag Qa7 QY QazG QayT Qxm QdQ QcK Qd4 QaW QaD QeH Qbi QcQ QaH QaQ QfC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Import Qav1 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n.
 
Import Qb4q Qb4w Qb4x Qb4c QuU Qaq Qc2 QQK Qgc Qgn.
 
Lemma Yh5S {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:YUD s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp&sg&rc&zn&A&B& (C&_) &E);exists hp,sg,rc,zn;exact(conj A(conj B(conj C E))). Qed.
Theorem Yh5T input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,
(w2n log+YJ<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yj ready tx(record_offset spec)=Word p/\ Yd7 ready p/\Yan ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory ready a=memory m a) /\
reached body sys Yll ready/\
evaluate(Yll,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock ready/\w2n YG<=w2n bs/\Yak bs tx/\w2n arr+128<=floor/\
w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YUD ready bs pl rows n bo arr tx log buf cell directory floor/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yeug start sys fin true lower bo arr pl rows n bs cell rv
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
assert(TgtB:w2n target+8<=w2n bs)by lia.
pose proof Group as(hM&oM&fM&HM&_&HighM&_&TxM&_).
assert(FitM:w2n tx+72<dimword 64)by(pose proof(w2n_lt hM);lia).
assert(Observed:
(Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YUD post bs pl rows n bo arr tx log buf cell directory floor) /\
(memory post target=memory sys target/\forall a,YB tx 72 a \/journal_header mid tx a ->memory post a=memory mid a)).
{ refine(Yeuo bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target/\forall a,YB tx 72 a \/journal_header mid tx a ->memory st a=memory mid a)D Out(Yn _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>conj(eq_trans(Keep target(or_introl(conj TargetLow TgtB)))(proj1 Seen))(fun a H=>match H with or_introl In=>eq_trans(Keep a(or_intror(or_introl In)))(proj2 Seen a H) |or_intror Ha=>eq_trans(Keep a(or_intror(or_intror(Yeur x mid tx a FitM(fun b B=>proj2 Seen b(or_introl B))Ha))))(proj2 Seen a H)end)) (conj FreshWord(fun a _=>eq_refl))_ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&BsG&_).
split;[exact(eq_trans(YeGH input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)(proj1 Seen))|].
intros a0 H0;rewrite<-(proj2 Seen a0 H0).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Visit AtWitness))as WOut.
destruct H0 as[In|Ha];[|exact(Yeuq input ctxt s0 k out u finish lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)res D Out WOut Tables ltac:(lia)U P Witness WTime a0(Yeur u mid tx a0 FitM(fun b B=>proj2 Seen b(or_introl B))Ha))].
destruct(YEv input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(Yn _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YjW u finish a0 res(YP _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u finish hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime). }
destruct Observed as(Done&SeenPost&TxPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YebT ent post _(proj1 Mm)Call).
exact(Yebk sys mid(YP _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YRF true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YNM start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeYL start sys mid M Base FreshSite Fresh)as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yar _ _ Fixed(_,sys)(YP _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor.
split.
{ split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YebS ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
exact Jmid. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbH))).
rewrite(YebS ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split;[|exact Zero].
exact(Yebw bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YHl bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group(Yh5S mid bs pl rows n bo arr tx log buf cell directory floor Catalog)))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(Ybna mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact JournalName|];split;[intros m Fm a0 In;rewrite Fresh in Fm;injection Fm as<-;exact(TxPost a0 In)|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yak bs tx)by(unfold Yak;lia).
destruct(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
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
End Qbpz.
Module Qbq0.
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
Import Qav2 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP.
 
Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YGu Yll)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb4x Qb4c Qae Qc2 Qbpx.
 
Import Qaz0 QaD QtA QcQ QaW QaQ Qayz QZ Qaq Qbpz.
Local Example system_constructor_rollback_globals_h:forallb(fun k=>tail_key_check k 6 YGu Yll)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh5U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\
Yj wrapper tx 32=Word address/\Yan wrapper address 24(n2w 0) /\
forall off,List.In off[16;24;48;64] ->exists p,Yj wrapper tx off=Word p/\Yd7 wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory wrapper a=memory m a) /\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\
w2n YG<=w2n bs/\Yak bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YnO wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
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
destruct(Yh5T input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor& (LogOrder&Journal&Cap&Headers&Zero) &JournalName&TxReady&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7m YGu Yll Yhl ready extlast rv
returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
assert(FitR:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(HdHp:forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n hp).
{ intros m Fm a0 Ha.
destruct(Yeup ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a0 Group(Yeur ready m tx a0 FitR(fun b B=>TxReady m Fm b(or_introl B))Ha))as(hp1&Hp1&_&Hi1).
unfold Qae.Yo in Ptr,Hp1;rewrite Ptr in Hp1;injection Hp1 as<-;exact Hi1. }
destruct(Y1k sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YczU input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQw.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals_keys5 as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHU _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeuE ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeuS ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YczZ ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdZV _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvN sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbK start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals_h as Checks;rewrite List.forallb_forall in Checks.
exact(YHU _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yj wrapper tx(record_offset spec)=Word p/\Yd7 wrapper p/\Yan wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YebM ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yj wrapper p off=Yj ready p off).
{ intros off H;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yj in*;rewrite Keep;[exact Slot|pose proof(YNg spec Mem);rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yd7 in*;rewrite KeepField by lia;exact Root|split].
+rewrite Dom;exact(proj1 Count).
+rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address&Pos&Slot&_&Count).
exists address;refine(conj Pos(conj LogOrder(conj _(conj _(conj _(conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off[<-|[<-|[<-|[<-|[]]]]].
+destruct(Empty 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1). }
split;[exact JournalName|];split;[intros m Fm a0 H0;rewrite Keep;[exact(TxReady m Fm a0 H0)|];destruct H0 as[In|Ha];[destruct In;lia|exact(HdHp m Fm a0 Ha)]|].
split;[intros m Fm a0 Ha;pose proof(HdHp m Fm a0 Ha);lia|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qbq0.
Module Qbq1.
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
Import Qaus QtA Qag.
Example wrapper_catalog_globals_keys8:forallb(fun k=>forallb(Qag.entry_ok k YdNo)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yh5V {F}(s t:state 64 F)msg ptr packet:code s=Yh ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached Ybf s YkN post/\Yl post=Yl mid/\
Ya post(strlit "out")packet/\evaluate(YkN,post)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\
table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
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
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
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
End Qbq1.
Module Qbq2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qauw Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QacU QaA Qtx QtD QFo QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qauy Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO.
 
Import Qaut Qaq QZ.
 
Import Qbq1 Q6H QtA.
 
Theorem Yh5W {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YMB s tx log address ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YMB en tx log address/\
reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\
YaT en bs tx msg fence first(Yah owns packet stop) /\
YnO en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaT mid bs tx msg fence first(Yah owns packet stop) ->YnO mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT t bs tx msg fence first(Yah owns packet stop) /\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh5V s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeuS s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Yd01 s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YebN s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Span96|split;[exact Reservation|split;[exact Retained|]]]]]]].
split;cycle 1.
{ intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeFn post last packet a(ValWord packet)(YP _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaT post bs tx msg fence first(Yah owns packet stop)).
{ change(YaT(Yl post)bs tx msg fence first(Yah owns packet stop));rewrite Post;exact Mt. }
pose proof(YeuF mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh4h post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaT(Yl t)bs tx msg fence first(Yah owns packet stop));rewrite Final;exact Lt.
- exact(YeuF last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbq2.
Module Qbq3.
Import QmA.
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
Import Qaq Qauy Qc0 QbF Qav2 QYi Qca Qez QaA Qb1 Qar Qo9 QJ6 Qmi QB1 Qa6 QxS QbN Qdm Qbr QaK QiV Qe6 QcH Qfc Qbc Qan QbT Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qav QY Qbo QZ QbB QaV QtD QaH Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import Qav3 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ.
 
Import Qbpx Qc2 Qbo Qae.
 
Import Qbpy Qb4c.
 
Import Qbq0 Qbq2 Q6H QtA QaD.
Theorem Yh5X input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YMB process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ycj process/\
evaluate(Ycj,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfb before/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Yby process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yg1 process msg te/\
Yak bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfZ process msg bs/\
YnO process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaT process bs tx msg fence first owns/\
(YaT mid bs tx msg fence first owns ->YnO mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT returned bs tx msg fence first owns/\
YnO returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yh5U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(Yexg input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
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
destruct(Yh5W wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YeuF call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(Y5w wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qae.Yo in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qae.Yo in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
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
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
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
split;[exact BodyTime|split].
{ refine(Yrv wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep(conj Fit Span96))))))))))))))))))))).
Qed.
End Qbq3.
Module Qbq4.
Import Qav5 Qas1 Qac4 QaA Qac3 Qby Qno Qkl Qav QAl Qfc QjF Qky Qbo Qad QZ Qae QNF.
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
Import Qmi Qrn QuT QlW QaX Qdg QY Qb1 QgN QK5 Qa2 Qab Qav6.
Local Opaque evaluate Yh.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Local Opaque Yh guestAst evaluate.
 
Definition Y3H:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts";"bal_idx_stor";"journal_n";"journal";"journal_cap"].
Example opening_catalog_names_kept_jstor:forallb opening_group_key Y3H=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh5Y input ctxt s0 k lower s t frame msg hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last/\Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Yl6 after frame/\
Yj after frame 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp/\(forall key,List.In key Y3H ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart) ->Ydf after frame msg).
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
assert(Keys:forall key,List.In key Y3H ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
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
Lemma Yh5Z input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->Ya1 s bs pl rows n bo arr tx log builder ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Yl6 after frame/\
Yj after frame 112=panSem.Word msg/\Yg1 after msg te/\Ya1 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\(forall key,List.In key Y3H ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,YcW s bs pl rows n bo arr tx log builder msg fence first ->Ydf after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp&old&fresh&H&Al&Hi&_).
destruct(Yh5Y input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)as(after&last&At&Ev&Cut&Exit&Cur&Names&Layout&Packet&Link&Keep&Fr&Keys&Handles).
assert(Env:Yg1 after msg te).
{ destruct Fields as(Sized&OrderEnv&Cell&Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Cell|rewrite Yq by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y5w s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yd8X s bs tx msg fence first _ Warm)]].
Qed.
End Qbq4.
Module Qbq5.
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
Import Qav7 Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbpf Qbpg Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Qbq4 Q6H QtA.
 
Theorem Yh5a input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->YaT s bs tx msg fence first owns ->YfZ s msg bs ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YMB s tx log address ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,YMB after tx log address/\
reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\Yl6 after frame/\Yj after frame 112=panSem.Word msg/\
Yg1 after msg te/\Ydf after frame msg/\YfZ after msg bs/\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT after bs tx msg fence first owns/\
YnO after bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YAY s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yh5Z input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YOU s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y0H s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
assert(IndexS:FLOOKUP(globals after)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Keys;cbn;tauto).
pose proof(YewC s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index IndexS)as Owned.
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
assert(Kept:YMB after tx log address).
{ apply(YebN s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp address Group Hp Domain Keep);[|exact Old].
intros key I;apply Keys;cbn in I|-*;tauto. }
exists after,last;split;[exact Kept|];split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem Yh5b input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->YaT s bs tx msg fence first owns ->YfZ s msg bs ->YnO s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YMB s tx log address ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,YMB after tx log address/\
reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\Yl6 after frame/\Yj after frame 112=panSem.Word msg/\
Yg1 after msg te/\Ydf after frame msg/\YfZ after msg bs/\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT after bs tx msg fence first owns/\
YnO after bs pl rows n bo arr tx log buf cell directory floor ceiling/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
destruct(Yh5a input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address
D U P Cover Site Name Empty Tables Recipient Catalog Old Run Time)as(after&last&Kept&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact Kept|];split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);split;[intros a Bound;apply Keep;lia|exact Keep].
Qed.
End Qbq5.
Module Q5j.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QD9 QXv Qauv Qc0 QbP QtD QaA Qb1 Qar QacU QaF Qbo Qae Qe9 QaK QQw Qah Qaa Qac Qbf QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.
Import QavQ Qb4Z Qb5U Qb5W Qb5X Qb5Y QeH Qag QG QbT Qaa QJ.
 
Theorem Yh5c {F}(after finish final:state 64 F)child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YBS false after finish final(ValWord child) ->YF finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->YaT finish bs tx msg fence first owns ->YnO finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->exists launch,reached Yay after prepared launch/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
YnO launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish/\globals launch=globals finish.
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
destruct(YewI finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(Yag false))Names)
(f_equal(fun g=>FLOOKUP g(Yag true))Names))as(Warm&Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YF;now rewrite Names|]]].
exact(conj Warm(conj Before(conj Mem Names))).
Qed.
Lemma YSf {F}(start out x y:state 64 F)p q:code start=Yh ->reached QG.entry_call start Yas out ->reached Yas out p x ->reached Yas out q y ->FLOOKUP(globals x)(strlit "journal")=FLOOKUP(globals y)(strlit "journal") /\FLOOKUP(globals x)(strlit "journal_cap")=FLOOKUP(globals y)(strlit "journal_cap").
Proof.
intros C Out X Y;pose proof(YP _ _ C _ _ Out)as Co.
destruct journal_globals_fixed as[(_&CJ)(_&CC)].
split.
- rewrite(proj2(Yal _ _ CJ Yas out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yal _ _ CJ Yas out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
- rewrite(proj2(Yal _ _ CC Yas out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yal _ _ CC Yas out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
Qed.
End Q5j.
Module Qbq6.
Import Qbpk QmA.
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
Import Qavz Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbpf Qbpg Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Qaq Qc2 Qbpj Qbpl Qbpn Qbpu Qbpv Qb4y Qb4c.
 
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->YJ0 m x tx.
Import Qbq3 Qbq5 Q5j Qb52 QnD QaB Qbf Q6H QtA QaD QbT.
Theorem Yh5d input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YMB process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
fresh_keep_h sys process tx/\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ycj process/\
evaluate(Ycj,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfb before/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Yby process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yg1 process msg te/\
Yak bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfZ process msg bs/\
YnO process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaT process bs tx msg fence first owns/\
Publish tx log buf directory msg fence first floor packet stop mid returned) ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YMB after tx log address/\fresh_keep_h sys after tx/\
Ya after(strlit "msg")msg/\Yby after msg/\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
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
YnO after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached Yay after prepared launch/\YGp launch tx log address/\fresh_keep_h sys launch tx/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
YnO launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/exists raised dispatch ended val finish post end_ YIG,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached Yay after YaI dispatch/\
YnO dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan dispatch msg 152 first/\
reached YaI dispatch Ywu post/\
evaluate(Ywu,post)=(Ydy raised val,end_) /\
Yl ended=Yl end_/\Yl finish=Yl ended/\
YBS raised after finish tailfin(ValWord child) /\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YnO post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\
Ydf post child msg/\
YaT post bs tx msg fence first owns/\
Yh50 post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns/\
(raised=false ->YaT finish bs tx msg fence first owns/\
YnO finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yay after prepared launch/\YGp launch tx log address/\fresh_keep_h sys launch tx/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
YnO launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->YaT tailfin bs tx msg fence first owns/\
YnO tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yby tailfin msg/\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(FreshRun:exists m,evaluate(Qc2.fresh_tx_call,sys)=(None,m)).
{ pose proof Run as R0;change(evaluate(YRF true,sys)=(Some(panSem.Return rv),fin))in R0;rewrite checked_transaction_fresh_prefix in R0.
destruct(YaD Qc2.fresh_tx_call _ _ _ _ eq_refl R0)as(m&Fm&_);exists m;exact Fm. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycj process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh5b input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
assert(TxAfter:fresh_keep_h sys after tx).
{ intros m Fm a H0;rewrite BelowMsg;[exact(TxP m Fm a H0)|].
destruct H0 as[In|Ha];[pose proof Warm as(h0&o0&f0&w0&_&_&_&_&TF0&FM0&_);destruct In;lia|exact(HdMsg m Fm a Ha)]. }
pose proof G as(hG&oG&fG&HG&_&_&_&TxG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hG);lia).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target/\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr&Low&High&To&_);rewrite TargetAtChild in To;injection To as<-;auto. }
pose proof AFields as(_&_&AZ&AJ&AC&_).
assert(WarmA:Yby after msg).
{ change(w2n msg+176<=w2n(theWord(Yj after msg 152)) /\w2n(theWord(Yj after msg 152))+88<=w2n(theWord(Yj after msg 160))).
rewrite !MessageFields by lia;exact WarmProcess. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AFields|];split;[exact TxAfter|];split;[exact Msg|];split;[exact WarmA|split;[exact JournalName|]].
split;[exact(Yn _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(Yh4i after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(Yh5c after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)as(launch&AtLaunch&LaunchRun&ActiveChild&Tables&Bound&Memory&LNames).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&Flag&_).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
assert(LJ:Yev2 launch log).
{ destruct(YSf start out launch after _ _(proj1 M)Out(Yn _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yev2;rewrite EJ,EC;split;[rewrite LNames;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)).
assert(LS:YGp launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yev3 m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbD _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]]]].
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
destruct(Yh59 input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)as(post&end_&YIG&Post&Continue&Return&Message&Code&New&NewCatalog&FirstPost&HandlePost&WarmPost&KeepOrder&TxRecip).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Dispatch Post))as MapPost.
assert(TxPost:fresh_keep_h sys post tx).
{ intros m Fm.
refine(YJ1 m after post tx Fit(TxAfter m Fm)(YJ1 after dispatch post tx Fit(Yeuu after dispatch tx _)TxRecip)).
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh5C post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->YaT finish bs tx msg fence first owns/\
YnO finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yay after prepared launch/\YGp launch tx log address/\fresh_keep_h sys launch tx/\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YF launch child/\
YaT launch bs tx msg fence first owns/\
YnO launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg/\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(Yh5O input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables&Final&TxEnded).
assert(TablesFinish:YaT finish bs tx msg fence first owns).
{ change(YaT(Yl finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(YeuF ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yl finish));rewrite End;exact(YQ _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain&_&Byte&_).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yl finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbD _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yl finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QQw.reached_byte_order _ _ _ _ Dispatch). }
destruct(Yh5c after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)as(launch&AtLaunch&LaunchRun&ActiveChild&LaunchTables&LaunchCatalog&Memory&LNames).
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
assert(LJ:Yev2 launch log).
{ destruct(YSf start out launch after _ _(proj1 M)Out(Yn _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yev2;rewrite EJ,EC;split;[rewrite LNames;change(FLOOKUP(globals finish)(strlit "journal_n")=Some(ValWord(n2w 0)));rewrite JournalStable;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YJ1 m post ended tx Fit(TxPost m Fm)TxEnded a H0)).
assert(LS:YGp launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yev3 m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbD _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YJ1 m post ended tx Fit(TxPost m Fm)TxEnded a H0)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]]]].
split.
- unfold dispatch_startup_fields,Yj in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yj dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(Ydbe input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yj in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->YaT tailfin bs tx msg fence first owns/\
YnO tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yby tailfin msg/\fresh_keep_h sys tailfin tx).
{ intro Exn;subst raised.
destruct(Yh5Q post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as((Tables&Bound) &TxE).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler&done_&H&HandlerFrame&Handler&EndTail&Names&Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaT handler bs tx msg fence first owns).
{ change(YaT(Yl handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(YeuF end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YF handler child)by(change(YF(Yl handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaO _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(Yh5R start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first(ValWord child)owns Cover M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)as(AfterHandler&AfterCatalog&TxH).
split.
- change(YaT(Yl tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- split;[exact(YeuF done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog)|].
split.
{ assert(OrderD:Yby dispatch msg).
{ apply(Yh56 after dispatch msg);[|exact WarmA].
intros i _;unfold Yj;rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh57 post end_ val bs tx msg fence first owns MapPost Message WarmPost Continue(KeepOrder OrderD))as OrderE.
assert(OrderH:Yby handler msg).
{ change(Yby(Yl handler)msg);now rewrite FromCode. }
change(Yby(Yl tailfin)msg);rewrite EndTail.
exact(Yh58 start handler done_ lower child msg(ValWord child)bs tx fence first owns
M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup Handler OrderH). }
intros m Fm;exact(YJ1 m post tailfin tx Fit(TxPost m Fm)(YJ1 post end_ tailfin tx Fit TxE(YJ1 end_ handler tailfin tx Fit(Yeut end_ handler tx FromCode)(YJ1 handler done_ tailfin tx Fit TxH(Yeut done_ tailfin tx EndTail))))). }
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
exact(conj(Yh5P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy)(conj Finished Exceptional)).
Qed.
End Qbq6.
Module Qbq7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qauw Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QacU QaA Qtx QtD QFo QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qauy Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO.
 
Import Qaut Qaq QZ.
 
Import Qbq1 Q6H QtA.
 
Import panProps.
Import finite_map.
Import Qauw QFP Qa2 QmJ.
 
Theorem Yh5e {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaT s bs tx msg fence first owns ->YnO s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YMB s tx log address ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YMB en tx log address/\
reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\
YaT en bs tx msg fence first(Yah owns packet stop) /\
YnO en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaT mid bs tx msg fence first(Yah owns packet stop) ->YnO mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT t bs tx msg fence first(Yah owns packet stop) /\
YnO t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory t a=memory mid a) /\
memaddrs t=memaddrs mid/\be t=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh5V s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeuS s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Yd01 s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YebN s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(YeFn post last packet a(ValWord packet)(YP _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid/\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1&_&E1&_);split.
- change(memaddrs(Yl t)=memaddrs(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(Yl t)=be(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(YbI k _(Ybx k 5)YkN(Check k K)post last _(YP _ _(proj1 M)_ _ ResultAt)Result). }
split;cycle 1.
{ split;[|exact(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT)))].
intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeFn post last packet a(ValWord packet)(YP _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaT post bs tx msg fence first(Yah owns packet stop)).
{ change(YaT(Yl post)bs tx msg fence first(Yah owns packet stop));rewrite Post;exact Mt. }
pose proof(YeuF mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh4h post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaT(Yl t)bs tx msg fence first(Yah owns packet stop));rewrite Final;exact Lt.
- exact(YeuF last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbq7.
Module Qbq8.
Import QmA.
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
Import Qaq Qauy Qc0 QbF Qav2 QYi Qca Qez QaA Qb1 Qar Qo9 QJ6 Qmi QB1 Qa6 QxS QbN Qdm Qbr QaK QiV Qe6 QcH Qfc Qbc Qan QbT Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qav QY Qbo QZ QbB QaV QtD QaH Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import Qav3 Qb4N Qb4U Qb4V Qb4W Qb4X Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ.
 
Import Qbpx Qc2 Qbo Qae.
 
Import Qbpy Qb4c.
 
Import Qbq0 Qbq2 Q6H QtA QaD Qbq3 Qbq7.
Import finite_map.
Import QFP.
 
Theorem Yh5f input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YMB process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ycj process/\
evaluate(Ycj,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfb before/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Yby process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yg1 process msg te/\
Yak bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfZ process msg bs/\
YnO process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaT process bs tx msg fence first owns/\
(YaT mid bs tx msg fence first owns ->YnO mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT returned bs tx msg fence first owns/\
YnO returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yh5U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(Yexg input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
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
destruct(Yh5e wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YeuF call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish&TxKeep&KeepAll).
pose proof(Y5w wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc2.fresh_tx_call,sys)=(None,m) ->forall a,YB tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qae.Yo in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qae.Yo in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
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
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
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
split;[exact BodyTime|split].
{ refine(Yrv wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep KeepAll)))))))))))))))))))).
Qed.
End Qbq8.
Module Qbq9.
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
Import Qbpw.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import Qav8 Qavz Qaw0 Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbpf Qbpg Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Qaq.
 
Import Qbq6 Qbq3 Qb52 Q6H.
Import Qbq8 Qbq7.
Import finite_map.
Import QFP.
 
Theorem Yh5g input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child before packet,reached body sys Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys Yfb before/\Ya before(strlit "out")packet/\
memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaT mid bs tx msg fence first owns ->YnO mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaT returned bs tx msg fence first owns/\
YnO returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YB tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k)).
destruct(Yh5d input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(Yh5f input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result&_&Dom&Byte&Keep&KeysR) &Cases).
exists after,tailfin,child,before,packet.
refine(conj A(conj T(conj B(conj OutWord _)))).
split;[|split;[|split]].
- change(memaddrs(Yl before)=memaddrs(Yl tailfin));rewrite Frame,<-Mid;exact Dom.
- change(be(Yl before)=be(Yl tailfin));rewrite Frame,<-Mid;exact Byte.
- intros a0 A0;change(memory(Yl before)a0=memory(Yl tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0).
- intros key K;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl tailfin))key);rewrite Frame,<-Mid;exact(KeysR key K).
Qed.
End Qbq9.
Module Q64.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qak QbB QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QeG QbC QQ Qau QbH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qak QbB QU QgP QaT Qfe Qc5 QaN QbC QaO Qbw Qax Qdg Qdm QaX Qbj.
 
Import QKB QbN QIW.
 
Example inc_closed:forallb(YaG YJc sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint inc_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],Seq a b=>YJc p&&excludes_site YJc sys_allowed a&&excludes_site YJc sys_allowed b|seq_first::r,Seq a b=>negb(YJc p) &&excludes_site YJc sys_allowed b&&inc_check r a|seq_second::r,Seq a b=>negb(YJc p) &&excludes_site YJc sys_allowed a&&inc_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YJc p) &&inc_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YJc p) &&sys_allowed f&&inc_check r b|_,_=>false end.
Definition Yh5h:=spine_route YJc(Yi guestFn_process_unchecked_system_transaction).
Example inc_route_checked:inc_check Yh5h(Yi guestFn_process_unchecked_system_transaction)=true/\
route_distinct Yh5h(Yi guestFn_process_unchecked_system_transaction)=true/\YJc Yfb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh5i {F} ds:forall p(s w:state 64 F)q,inc_check ds p=true ->code s=Yh ->reached p s q w ->YJc q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[inc_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya2 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(Yfi _ _ _ _ C Step)as Ct.
inversion Step;subst;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(Yfi _ _ _ _ C Step)as Ct.
destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ inc_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaU _ _ inc_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Theorem YGo {F}(sys w1 w2:state 64 F):code sys=Yh ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb w1 ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb w2 ->w1=w2.
Proof.
intros C R1 R2;destruct inc_route_checked as(Chk&Dst&Mk).
exact(Yef8 _ _ _ _ _ _ C Dst(Yh5i _ _ _ _ _ Chk C R1 Mk)(Yh5i _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Q64.
Module QbqA.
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
Import Qbpw.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import Qav8 Qavz Qaw0 Qb4N Qb4U Qb4V Qb4Y Qb4Z Qb4a Qb4f Qb4g Qb4h Qb4i Qb4n Qb5U Qb5W Qb5X QbpO QbpP QbpQ QbpR Qb4W Qb4X QbpW QbpX QbpY QbpZ Qbpa Qbpb Qbpc Qbpd Qbpe Qbpf Qbpg Qbig QbpS Qb5V Qb5Y QbpT QbpU QbpV.
 
Import Qaq.
 
Import Qbq6 Qbq3 Qb52 Q6H.
Import Qbq8 Qbq7.
Import Q64 QVO QbnR.
Import finite_map.
Import QFP.
 
Theorem Yh5j {F}(sys after tailfin before after2 tailfin2 before2:state 64 F)(child child2 packet packet2:word 64):code sys=Yh ->reached body sys Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached body sys Yfb before ->Ya before(strlit "out")packet ->reached body sys Yay after2 ->evaluate(Yay,after2)=(Some(panSem.Return(ValWord child2)),tailfin2) ->reached body sys Yfb before2 ->Ya before2(strlit "out")packet2 ->memaddrs before2=memaddrs tailfin2 ->be before2=be tailfin2 ->
(forall a,(forall i,i<96 ->a<>(packet2+n2w i)%w) ->memory before2 a=memory tailfin2 a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals before2)k=FLOOKUP(globals tailfin2)k) ->memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros Code A T B O A2 T2 B2 O2 D2 E2 K2 G2.
assert(Ea:after2=after)by exact(YNi sys after2 after Code(Yn _ _ _ _ _ _ A2(Yqy after2))(Yn _ _ _ _ _ _ A(Yqy after))).
subst after2;rewrite T in T2;injection T2 as Ec Et;subst tailfin2.
assert(Eb:before2=before)by exact(YGo sys before2 before Code B2 B);subst before2.
unfold Ya in O,O2;rewrite O in O2;injection O2 as Ep;subst packet2.
exact(conj D2(conj E2(conj K2 G2))).
Qed.
End QbqA.
Module QOT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
 
Definition Yh5k {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:=let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall p k,YdF msg item p k ->
(forall b len,Yvq s sources b len ->YV b len p k) /\
forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b len,YZ ix b len ->YV b len p k) /\
Y7 s bs tx msg fence first(YdF msg item) /\
YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>YlE X s dir packet h ps rs zs/\
forall p k,YdF msg item p k ->Ycx ps rs zs p k).
Lemma Yh5l {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YkB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yg9 s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
((exists p k,YdF msg item p k) ->Yh5k s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item) ->Yh3I s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Check.
refine(Yh3O s ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item Loop Data Name _ _).
- intros b len H;exact(proj1(Check(ex_intro _ b(ex_intro _ len H)))b len H).
- intros Hit;exact(proj2(Check Hit)).
Qed.
End QOT.
Module QbqB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpp Qxf QbP Qxz QU QQ QJ QHb QaR QN Qaq Qas QG Qb6C Qkm Qaxn Qae Qa3 Qad QcF.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yh5m {F}(initial s t:state 64 F)hp buf ret bs msg ix ws pl X item:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhH true)s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->w2n msg+176<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->Yg9 s ws bs pl msg X item ->YbX s hp ws item ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,YZ ix b len ->w2n bs<=w2n b/\ YV buf 64 b len) ->Yaw(YZ ix)item ->evaluate(YhH true,s)=(Some(panSem.Return ret),t) ->Yg9 t ws bs pl msg X item/\ (forall top,Yo t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T MH Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88/\len=w2n bs-88) \/YdF msg item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J&_)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_&_&_&_&Start&_&Str&R).
exact(Yhi s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YV b n buf 64).
{ intros b n[(-> & ->)|(_&A)];[left;change(w2n(n2w 88:word 64))with 88;lia|right;lia]. }
assert(Index:YEb s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J&_)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YBD _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YeO6 hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YeOB initial(YhH true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Keep).
split.
2:{ intros top Ptr;destruct Final as(q&Q&_&Grow&_).
unfold Yo in Ptr,Q;rewrite Ptr in Q;injection Q as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW&Placed&Slot&Width&Older&Ready&Loc&High).
assert(Dz:Yg9 s ws bs pl msg Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Yh3L s t ws bs pl msg Z item L D Byte Keep Early Dz)as(_&New&S1&_&_&R1&_).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
End QbqB.
Module QbqC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QboW Qboj Qpp Qxf Qaq Qae Qaxu Qad QcF.
Open Scope N_scope.
Lemma Yh5n {F}(s t:state 64 F)ws bs pl msg X item h top:88<=w2n pl ->w2n ws+40<=w2n bs ->Yo s h ->Yo t top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yg9 s ws bs pl msg X item ->YbX s h ws item ->scan_words s t bs msg item ->Yg9 t ws bs pl msg X item/\YbX t top ws item.
Proof.
intros L End Ptr Now G Data Cache(Dom&Byte&Early&Words&Grow).
pose proof Data as(PW&_&_&_&_&_&Loc&High).
split.
- refine(YwI t ws bs pl msg(YdF msg item)X item _(fun b len J _=>High b len J)).
refine(Yh3L s t ws bs pl msg _ item L Dom Byte _ Early(YwI s ws bs pl msg X(YdF msg item)item Data(fun b len J _=>J))).
intros b len a(J&A);exact(Words b len a J A).
- refine(YeOY s t h top ws item Cache(Grow h top Ptr Now)Dom Byte G _).
intros b len a[(-> & ->)|J]C.
+unfold YB in C;apply Early;lia.
+destruct(Loc b len J)as[(P&E)|A].
*unfold YB in C;apply Early;lia.
*exact(Words b len a J A C).
Qed.
End QbqC.
Module QbqD.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QboZ QbP Qxz Qar Qcs QT Qag Qav QbF Qan Qaj QfX QQ Qcz Qab Qai Q2M Qao QJ Qac Qcn Qaa Qaq Qas QG Qaqh Qb9F Qars Qae Qad.
Open Scope N_scope.
Import QbNT Qb8 Qaxl QbnV Qpp Qxf QbT1 Qb7A Qa3 QbNb QcF.
Theorem Yh5o input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->YaB s hp st ->(forall b len,YZ st b len ->w2n bs<=w2n b) ->Yba start ws ->YbX s hp ws item ->Yg9 s ws bs pl msg X item ->Yaw(YZ st)item ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st)) /\
YaB t top st/\Yaw(YZ st)next/\
YbX t top ws next/\Yg9 t ws bs pl msg(YgY s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB Bs BM MH Named Live Floor Work Ready(PW&Placed&_&_&_&_&Loc&High)Gap Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yhw Ycq s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:Ygg s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ycq,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Yh17 input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)as(Pt&h&next&Hp&New&Locations&Carry&Updated).
unfold Yo in Hp;rewrite P in Hp;injection Hp as<-.
destruct Live as(BaseSt&W&Wide&Live).
pose proof(Yhi s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _(conj _(conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(Yar _ _(proj1 storage_index_global_closed)(Ycq,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(YfL s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(YF7 input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L&E).
apply(Yf5T input ctxt s0 k sys s t ret nib hp a lower(YZ st)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_&Slot&Width&Older&R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End QbqD.
Module QbqE.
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
Import Qpp Qboj QbqB QbqC QbqD QboV QboY QboW QeE QT Qag Qb7A QU Qav Qan Qaj Qbnq QlU QQ Qab Qai Q2M QJ QaV Qb8 Qac Qaa QN Qaq Qas QG Qne Qaxu Qaxn Qae QdX QcF.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque Yh guestAst evaluate.
Theorem Yh5p input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ynq en tx addr ->Yh2m en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yg9 en ws bs pl msg X item ->Yo en hp ->YbX en hp ws item ->w2n ws+40<=w2n bs ->Yba start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->exists next,Yg9 t ws bs pl msg(YgY en t X)next.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx R Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yae _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
refine(Yh3T en t ws bs pl msg X item addr buf rv Me L ltac:(lia)BM Data Key KB Run _).
intros u last Hit LocalK Ev E Cl.
pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs msg item ->Yg9 z ws bs pl msg X item/\YbX z h ws item).
{ intros p z h Site H Words.
refine(Yh5n en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yal _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yh2w en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words)|(before&mid&val&Seen& (R1&Words) &Mark&Exit)];destruct R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YZ st b len ->w2n bs<=w2n b/\YV buf 64 b len)by(intros b len J;destruct(Order b len(or_introl J))as(A0&_&_&Away);split;[lia|exact Away]).
- destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yh5m start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
exists item;exact(YwI last ws bs pl msg X _ item Final(fun b len _ J=>or_introl J)).
- destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaO _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(Yh5o input ctxt s0 k sys before mid bs pl msg h nib lower val ws item X st D Sys Site U Pair H Al Low Lim
ltac:(now rewrite Eq)ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live h H) (fun b len J=>proj1(Floor b len J))Work CacheB DataB Gap Mark ltac:(lia))as(top&next&P&Al' &Grow&Name' &Live' &Gap' &WC&DM).
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yh5m start u last top buf rv bs msg st ws pl(YgY before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)Align LocalK(YO9 mid u ws bs pl msg _ next L Exit DM)(YwO mid u top ws next Exit WC)Name' Size(Qaxn.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
exists next;refine(YwI last ws bs pl msg _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
+intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
+intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yo(Yl last)q);rewrite<-E;exact Q.
Qed.
End QbqE.
Module QbqF.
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
Import QaA Qpp QbqE QboM Q7K QHn Qboe Qbof QeE Qar QA8 QT Qb7A QU QbF Qan QboE Qyz Qbnq Qa6 Qai QJ Qb9 QN QG Qvx QyD QsT Qcj QdX QcF.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque Yh guestAst evaluate.
Lemma Yh5q {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yg9 en ws bs pl msg X item ->Yh3I en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->Yh2Y en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Name(_&_& (_&Slot) &_&_& (h&Live) &_) (w&r&Geometry).
assert(Ready:exists top,YbX en top w r).
{ destruct Geometry as[(_&W)|( (top&_&W) &_)];[exists bs|exists top];exact W. }
destruct Ready as(top&N& (_&SlotR) &_&_&R).
rewrite Name in N;injection N as<-.
assert(item=r).
{ apply(Ya8 en h top item r(YaQ _ _ _ Live)(YaQ _ _ _ R)).
rewrite Slot in SlotR;now injection SlotR. }
now subst r.
Qed.
End QbqF.
Module QTT.
Import list.
Import pan_commonProps.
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
Import QaA QbP Qev QY Qb37 Qa9 Qb9 Qby QeJ QRu QWM Qbh QaI QaxY QaR QOS Qaq Qas QboC QyD QbnX Qbni QaQ Qae Qcj QIk.
Open Scope N_scope.
Import QHn Qyz Qvx Qkm QjH Qac QZ Qd6 QNc QmA QXo.
Lemma Yh5r {F}(s t:state 64 F)msg:Yl t=Yl s ->YmA s msg ->YmA t msg.
Proof.
intros E H hp ix P N R.
change(Yo(Yl t)hp)in P;change(YaB(Yl t)hp ix)in R.
change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)))in N.
rewrite E in P,N,R;destruct(H hp ix P N R)as(A&M&W).
split;[change(Yh39(Yl t)msg ix);rewrite E;exact A|split;[exact M|]].
intros ws q Bind J Q.
change(List.Forall2(YaR(Yl t)msg)message_access_rows ws)in Bind.
rewrite E in Bind;exact(W ws q Bind J(YBu t s hp q(eq_sym E)Q)).
Qed.
Lemma Yh5s {F}(s:state 64 F)msg dir buf:YMQ s dir buf ->w2n buf<=w2n msg ->Yby s msg ->YmA s msg.
Proof.
intros Span B(M&K)hp ix H N R;split;split.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J p w S;right;pose proof(Span hp ix H N R p w S).
pose proof(YGN s msg ws Bind M K q J);lia.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J Q b n p w I S;right;pose proof(Span hp ix H N R p w S).
pose proof(YGN s msg ws Bind M K q J);pose proof(Ypx s hp q b n Q I);lia.
Qed.
Lemma Yh5t {F}(s t:state 64 F)msg:w2n msg+176<=dimword 64 ->
(forall a,YB msg 176 a ->memory t a=memory s a) ->forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec).
Proof.
intros Fit W spec[<-|[<-|[]]];unfold Yj;apply W;unfold YB;cbn[record_offset];rewrite Yq by lia;lia.
Qed.
Lemma Yh5u {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yb9 X u v ->YkB u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydn u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YmA u msg ->YmA v msg.
Proof.
intros Keep(Initial&Cov&_&_)(_&_&_&_&Cover)Nt P hp' ix H' G' I'.
destruct Initial as(Runtime&hu&parts&records&zones&o0&f0&ix0&Hu&Dir&B0&T0&G0&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
assert(Eix:ix=st).
{ apply(YFX u v hu hp' st ix(YaQ u hu st Rst)(YaQ v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
destruct(P hu st Hu Nx Rst)as((M&W) &_&Whole).
destruct(Yzp u bs tx msg fence first hu owns Runtime Hu)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
pose proof Runtime as(h1&o1&f1&w1&Ph1&_&Max&BsFit&TxFit&FM&MF&FH&_).
assert(WordEq:forall a,YB msg 176 a ->memory v a=memory u a).
{ intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_introl C))))as(b&n&Xb&D);exact(Keep b n a Xb D). }
split;split;[exact M| |exact M|].
intros warm q Bind J b len S.
destruct(Yf0P u v msg _ _ _ Warm Bind(Yh5t u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
rewrite E;exact(W ws r Warm I b len S).
intros warm q Bind J Q b len p w Iq S.
destruct(Yf0P u v msg _ _ _ Warm Bind(Yh5t u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;now right).
pose proof(proj1(proj1 Gr r InR))as R.
assert(q=r).
{ apply(YFX u v hu hp' r q R Q E).
intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _(Yx r)(ex_intro _ 88(conj InR(conj(or_introl(conj eq_refl eq_refl))C)))))))))as(z&k&Jz&D).
exact(Keep z k a Jz D). }
subst q;exact(Whole ws r Warm I R b len p w Iq S).
Qed.
End QTT.
Module QbqG.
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
Import Parameters.
Import Qbk5 QDc Qbk6 QbXO Qblo Qar QT Qd2 QaJ QZ Qap QaF QaD QQ Qbk Qab Qce Qao QJ QaV Qac QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Definition Yh5v main(start:state 64 F)lower ws:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yre x z ws bs.
Theorem Yh5w main(start t:state 64 F)lower ev rec ws:mapped start ->Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs<=scratchStart ->lower<=clock(snd(evaluate(main,start))) ->Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo kb main start lower ->Yh5v main start lower ws ->evaluate(YA,s)=(None,t) ->Yre s t ws bs.
Proof.
intros Map Live Site Fetch Fe Gap Lo Roof Time Writers Keep Call q Lq Hq.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Outside:YeF ev rec q).
{ pose proof Fe as(Base&End&_).
change(w2n ev+280<=2965299200)in End.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;try cbn in I;lia);
[cbn in I|];lia. }
refine(proj2(YgR1 255(or_intror(or_introl eq_refl))main start s t ev rec q
Live Site Fetch M Fe Gap Outside _ Call)).
intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
set(P:=fun x:state 64 F=>Step x/\memory x q=memory s q).
enough(Done:P y)by exact(proj2 Done).
refine(YgRZ h y ev P r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Move(Old&Q);split.
+exact(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+exact(eq_trans(proj2(proj2(proj2 Move))q ltac:(lia))Q).
- intros site f args x p ls rt v z Name At Here(Old&Q)En Eval Bound;split.
+exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound).
+exact(eq_trans(Keep h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound q Lq Hq)Q).
- split;[|exact(f_equal(fun x:state 64 F=>memory x q)Eq)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Layout.
End QbqG.
Module QbqH.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcI QoU Qbk5 Qbkb QbT7 QhH Qb83 QfM Q6P QgR Q8Y Qyq Qar QT Qan QaJ QaF Qwo QaD QoT QQ QaK Qai QJ Qaa QN QG QbT3 QbmE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yh5x {F}(s t:state 64 F)bs:=forall ws item,YaC s ws item ->Ycf s ws bs ->Ycf t ws bs.
Theorem Yh5y input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Yh5x s t bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders(Loc&Marks&_)Good Keep Layout.
destruct(YWJ start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(Yguy s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call)as Step.
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)as(ws&item&items&Placed&Gap0&Common&Prefix).
destruct(Step ws item items Placed Gap0 Common Prefix)as(PostRows&PostCache).
destruct Layout as(w&row&_&Work&PW&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists ws,item,items;exact(conj Work(conj PW(conj(Keep ws item(proj1 Prefix)Placed)
(conj Position(conj PostCache(conj(proj1 Gap0)PostRows)))))).
Qed.
End QbqH.
Module QbqI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbk7 QbqG Qbk5 Qbka QbkX Qbk8 QbkQ QbqH Qbk9 Qb83 QfM Q6P Qxl Qee Qyq Qty Qar QY QT Qfa Qan QaJ Qaj QaD QQ Qa6 QbO Qab Qai QJ Qb8 QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Yh5z input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrE msg tx s ->Yf9 s tx ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->Yh5v s bs pl rows n bo arr tx log buf address msg fence first lo kb main sys lower ws) ->Yh5x s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Band ws item Live Placed.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof Layout as(w&row&_&Work&_&_&_&Prefix&_).
destruct(live_cache_unique s ws item w row Live(proj1 Prefix))as(-> & ->).
apply(Yhe s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
assert(Bounds:88<=w2n ws/\w2n ws+40<=w2n bs).
{ destruct Live as(hp&_&_&_&Base&_& (_&Sl) &_&A&_).
destruct Placed as(u&v&_&tab&_&_&_&_&SlotWs&Bound&_).
unfold Yj in Sl;rewrite SlotWs in Sl;injection Sl as Id;rewrite Id in Bound.
change sourceBase with 2701131776 in Base;lia. }
assert(Roof:w2n bs<=scratchStart).
{ destruct Prefix as(_&_&_&h&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n h<=scratchStart)in Max;lia. }
intros q Lq Hq.
refine(Yh5w s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec ws
M(proj1 St)Site Fetch Fr Gap(YcE s ev rec St)Roof Time _(Band ws(proj1 Bounds)(proj2 Bounds)Work)Run q ltac:(lia)Hq).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygu6 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygu4 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygu5 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygum input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yguu input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygux input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbqI.
Module QbqJ.
Import asm.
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
Import Qjt Qbk5 QbXn Qblo Qar QY QT QU Qcx QZ QaD QQ QbO Qab Qbl Qao QJ Qb9 Ql9 QN Qaq Qas SiteTracker QbmJ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynj o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma Yh60 ws(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yre x z ws bs.
Proof.
intros M B At Here En Run Low End.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yx peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya8 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:Yaw(fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(Ygyo y z ev hp a _ v(n2w 88)(w2n bs+80-88)Mx Act(conj(Ycg y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
ltac:(now change(w2n(n2w 88:word 64))with 88)ltac:(lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia)
(proj1(Yfk _ _)Away _ _(conj eq_refl eq_refl))q _).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Warm.
End QbqJ.
Module QbqK.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QEy Qjt Qbk5 QCd QOM QOi Qee Qb6 Qblo Qyq Qbme QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qao Qts QJ Qb8 Qac Qah Qaa QN QdC SiteTracker QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yh61 ws input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->Yre en t ws bs.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Low Top Work.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(proj2(proj2(YgzV ws sys input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Sys Site Low Top Work Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0))).
Qed.
Theorem Yh62 ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yba boot ws ->Yre x z ws bs.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh61 ws input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR
Low Top Work).
Qed.
End QbqK.
Module QbqL.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbk5 QDc QbYO QbkS QbWZ QbXf Q6P QbhV Qee Qblo Qyq QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yh63 ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Yre x z ws bs.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo boot ev kb Layout Good Ev)as(w&item&L0&Placed&Gap0&Seed&Pref0).
destruct(Old w item L0 Placed Gap0 Seed Pref0)as(_&_&_&_&hp&old&fresh&warm& (H&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q Low Top.
refine(YZl input ctxt initial k y z ev hp v q D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex H Max ltac:(lia)_ Call).
refine(Yguo s y ev rec l q Packet Fr Slot Header _ _).
- change(w2n hp<=scratchStart)in Max;lia.
- intros data cap Data Size Small Heap.
destruct(proj1(proj1 Good)ev Ev l data cap Slot Data Size Small Heap)as(Above&_);left;lia.
Qed.
End QbqL.
Module QbqM.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QbXV QbYS QbYP Qbk3 Qbk5 QDc QbYO QbkR QbXf Qb83 Q6P QbhZ QbhV QbhX Qee Qb6 Qbhd Qblo Qyq Qty QiA Qd0 Qar Qcs QY QT Qag QDA Qcc Qan QaJ Qap QfQ QaF Qaj QaD QAK QQ Qiw Qa6 QbO Qab Qai Qbl Qao QJ Qac QeN Qaa Qm3 QN QdC SiteTracker QG QcY QhO Qae Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yh64 {F} ws(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=fun u=>Ynj s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Yb8 s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Yre x t ws bs.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Es)as(w&item&L0&Placed&Gap0&Seed&Prefix).
destruct(Old w item L0 Placed Gap0 Seed Prefix)as(_&_&_&_&ptr&old&fresh&warm& (Now&_&_&BT&TF&FM&MF&FH&_) &_).
intros a Low Top.
refine(Ygtx s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
-
intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.
Theorem Yh65 ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YrE msg tx s ->Yf9 s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Yre x z ws bs.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygun input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygpi input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh64 ws boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QbqM.
Module QbqN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbk7 QbqG Qbk5 Qbka QbkX Qbk8 QbkQ QbqH Qbk9 Qb83 QfM Q6P Qxl Qee Qyq Qty Qar QY QT Qfa Qan QaJ Qaj QaD QQ Qa6 QbO Qab Qai QJ Qb8 QN QG QbqI QbqJ QbmT QbqK QbqL QbqM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Yh66 input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrE msg tx s ->Yf9 s tx ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->Yh5x s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
refine(Yh5z s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l a b D Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run _).
intros ws Low Top Work.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Yh60 s bs pl rows n bo arr tx log buf msg fence first Before After ws
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low Top).
- exact(YgzD ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Low Top Work).
- exact(YgzB ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Low Top Work).
- exact(Yh62 ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Low Top Work).
- exact(Yh63 ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yh65 ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbqN.
Module QbqO.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition YYt(bs tx msg base:word 64)off:Prop:=
(base=bs/\off=72) \/ (base=tx/\ (off=8 \/off=40)) \/
(base=msg/\ (off=152 \/off=160)).
Definition Yh67 {F}(s t:state 64 F)bs tx msg:Prop:=forall base off,YYt bs tx msg base off ->Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r.
Lemma Yh68 {F}(s u t:state 64 F)bs tx msg:Yh67 s u bs tx msg ->Yh67 u t bs tx msg ->Yh67 s t bs tx msg.
Proof.
intros A B b i P;destruct(A b i P)as(E&H);destruct(B b i P)as(D&G).
split;[now rewrite D|intros h r Slot R;apply G;[now rewrite E|exact(H h r Slot R)]].
Qed.
Lemma Yh69 {F}(s t:state 64 F)bs tx msg:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yh67 s t bs tx msg.
Proof.
intros E D B b i _;split;[unfold Yj;now rewrite E|].
intros h r _;exact(YhF s t h r E D B).
Qed.
Lemma Yh6A {F}(s t:state 64 F)bs tx msg:Yl t=Yl s ->Yh67 s t bs tx msg.
Proof.
intro E;apply Yh69;[exact(f_equal(@memory _ _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)].
Qed.
Lemma Yh6B {F}(s:state 64 F)bs tx msg old fresh warm base off h r hp owns:List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->YYt bs tx msg base off ->Yj s base off=Word(Yx r) ->YaP s h r ->List.In r old \/ (List.In r fresh/\exists spec,List.In spec tx_rows/\record_offset spec=off/\base=tx) \/List.In r warm.
Proof.
intros B T W G P Slot Tr.
assert(Find:forall specs items spec,List.Forall2(YaR s base)specs items ->List.In spec specs ->record_offset spec=off ->
(forall q,List.In q items ->List.In q((old++fresh)++warm)) ->List.In r items).
{ intros specs items spec Bind Member Off Inc.
destruct(Ybn _ _ _ _ spec Bind Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q items)by(rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Off,Slot in Read;injection Read as Same.
now rewrite(Ya8 s h hp r q(proj1 Tr) (proj1(proj1 G q(Inc q I)))Same). }
destruct P as[(-> & ->)|[(-> &D)|(-> &D)]].
- left;apply(Find _ _ YaF B);[apply in_or_app;right;now left|reflexivity|].
intros;apply in_or_app;left;apply in_or_app;auto.
- right;left.
assert(Spec:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct D as[->| ->];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];split;[cbn;auto 10|reflexivity|cbn;auto 10|reflexivity]. }
destruct Spec as(spec&I&E);split;[|exists spec;auto].
apply(Find _ _ spec T I E);intros;apply in_or_app;left;apply in_or_app;auto.
- right;right;destruct D as[->| ->];
[apply(Find _ _(Build_record_table 152 20 24 4)W)|apply(Find _ _(Build_record_table 160 52 56 4)W)];
[cbn;auto|reflexivity|intros;apply in_or_app;auto|cbn;auto|reflexivity|intros;apply in_or_app;auto].
Qed.
End QbqO.
Module QbqP.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU Qb9 Qkt Qoy QaI Qaq Qas Qb90 QaQ Qbq QaW QbqO QgJ Qbb Qaz Qa9 Qbd Qcp QeQ Qei QbXi QOZ Qar Qe0 Qap Qbn QQ QeF Qce Qac Qbh QN QEL Qae Qb8r QbMg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:= (fun s:state 64 F=>Yao s bs pl rows n bo arr tx log builder msg fence first).
Definition Yh6C(s t:state 64 F):=RM t/\Yh67 s t bs tx msg.
Lemma Yh6D(s t:state 64 F):RM s ->Yl t=Yl s ->Yh6C s t.
Proof. intros R E;exact(conj(proj1(Yfxc bs pl rows n bo arr tx log builder msg fence first s t R E))(Yh6A s t bs tx msg E)). Qed.
Lemma Yh6E(s u t:state 64 F):Yh6C s u ->Yh6C u t ->Yh6C s t.
Proof. intros(_&A)(B&C);exact(conj B(Yh68 s u t bs tx msg A C)). Qed.
Lemma Yh6F(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yh6C s t.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)R
H D B Keep;split;[exact R|intros base off P].
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yj;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yeq s t h r Tr D B).
pose proof(Yh6B s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp _ r b size Group I Seg)as Low.
unfold YB in Cell;apply Keep;lia.
Qed.
End Steps.
Import ListNotations.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@Yh6C F bs pl rows n bo arr tx log builder msg fence first).
Lemma Yh6G(o s t:state 64 F):Yl t=Yl s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Yh6E bs pl rows n bo arr tx log builder msg fence first o s t A(Yh6D bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.
Lemma Yh6H(o s t:state 64 F):E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp&_&_&_&H&Al&Max&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YVH s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H
ltac:(unfold Yo;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max)
(K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Yh6E bs pl rows n bo arr tx log builder msg fence first o s t A(Yh6F bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.
Lemma Yh6I(o s t:state 64 F):Yln s t ->E o s ->E o t.
Proof.
intros(G&D&B&W)A;refine(Yh6H o s t A D B _ W);intros;now rewrite G.
Qed.
End Steps.
End QbqP.
Module QbqQ.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ QbqO QbqP Qfq QaH Qby Qb8V Qlx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yh6J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yh67 s t bs tx msg ->memaddrs t=memaddrs s ->YJ9 s bs tx msg ->YJ9 t bs tx msg.
Proof.
intros(h0&_&_&_&H0&_)R P Dom((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,YYt bs tx msg base off ->Yj s base off=Word(Yx r) ->YaP s h r ->Yj t base off=Word(Yx r) /\YaP t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh6B t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,YYt bs tx msg msg off ->YjQ s msg off ->YjQ t msg off).
{ intros off K L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Slot&Tr);exists r;exact(Move msg off h0 r K Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YYt;auto 6) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+destruct(Move tx 8 ha a ltac:(unfold YYt;auto 6) (proj2 Sa)Ra)as(S&T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+destruct(Move bs 72 hb b ltac:(unfold YYt;auto 6) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[unfold YYt;auto 6|exact Aa].
- apply Link;[unfold YYt;auto 6|exact Ak].
Qed.
End QbqQ.
Module QbqR.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ QbqO QbqP Qfq QaH Qby Qb8V Qlx QbqQ Qb8X.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition Yoo {F}(origin x:state 64 F)bs tx msg:Prop:=YJ9 x bs tx msg/\
forall off,off=152 \/off=160 ->Yj x msg off=Yj origin msg off.
Lemma pinned_frame {F}(origin x y:state 64 F)bs tx msg:Yl y=Yl x ->Yoo origin x bs tx msg ->Yoo origin y bs tx msg.
Proof.
intros E(R&K);split;[exact(Yf3P x y bs tx msg E R)|].
intros off I;change(Yj(Yl y)msg off=Yj origin msg off);rewrite E;exact(K off I).
Qed.
Lemma Y57 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yh67 s t bs tx msg ->memaddrs t=memaddrs s ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros A B P D(R&K);split;[exact(QbqQ.Yh6J s t bs pl rows n bo arr tx log builder msg fence first A B P D R)|].
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))));exact(K off I).
Qed.
End QbqR.
Module QbqS.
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
Import Parameters.
Import QaA Qb6 Qbgy QT Qag QU QRo Qe5 Qcc QaJ QbD Qap QaF QaU QQ Qbk QaE Qce QJ Qgl Qac QoF Qil QaI Qm3 QN QGf QbEw Qat Qgx QbqR QbqP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Lemma Yh6K {F} (op:N) (Kind:List.In op Yfb7)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Ya5 a ev rec ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->let Q:=fun y=>(Yao y bs pl rows n bo arr tx log builder msg fence first/\Yoo a y bs tx msg) /\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y in(forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->
(Yao y bs pl rows n bo arr tx log builder msg fence first/\Yoo a y bs tx msg)) ->evaluate(YA,a)=(None,out) ->Yoo a out bs tx msg/\YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I&St).
split.
{ exact(conj(Ycm x y bs pl rows n bo arr tx log builder msg fence first SF(proj1 I))
(pinned_frame a x y bs tx msg SF(proj2 I))). }
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
assert(Qu:Q u).
{ split.
- destruct(Yh6H bs pl rows n bo arr tx log builder msg fence first z z u(Yh6D bs pl rows n bo arr tx log builder msg fence first z z(proj1 Qz)eq_refl)D B
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)ltac:(intros p H0;apply Words;lia))as(Ru&Peers).
exact(conj Ru(Y57 a z u bs pl rows n bo arr tx log builder msg fence first(proj1 Qz)Ru Peers D(proj2 Qz))).
- destruct(YnS entry u ev rec err v[strlit "ev";strlit "cur_cont";strlit "evm_empty"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(K&_).
split;[unfold YF;rewrite K by(cbn;auto);exact Ez|].
split;[rewrite K by(cbn;auto);exact Cz|].
destruct Bz as(w&W0);exists w;rewrite K by(cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
Qed.
End QbqS.
Module QbqT.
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
Import Parameters.
Import QbMi Qbk5 QDc Qbk6 Qwc Qqz QbP Qar QT Qag QU QRo Qe5 Qf5 Qcc QaJ QbD Qap QaF QaD QaU QQ Qbk Qab QaE Qce Qao QJ QaV Qac QoF Qil QN QGf QbEw SiteTracker Qat.
Import Qb8V QbqR QbqP QbqS QaI.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Context(head:state 64 F)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Inv:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(F:=F)).
Local Abbreviation Both:=(fun x=>Inv x/\Step x).
Definition Yh6L main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->Both x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Both z/\YqX x z bs tx msg.
Theorem Yh6M main(start t:state 64 F)lower ev rec:mapped start ->Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Yh6L main start lower ->
(forall x,Step x ->Yao x bs pl rows n bo arr tx log builder msg fence first) ->Inv s ->evaluate(YA,s)=(None,t) ->Inv t/\YqX s t bs tx msg.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Tables Initial Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,y) ->Yaf r ->Both y/\YqX s y bs tx msg).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgRZ h y ev(fun u=>Both u/\YqX s u bs tx msg)r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z Mx Move((Gx&Old) &Re);split.
2:{ refine(YzP s x z bs tx msg Re _).
pose proof(Yh6I bs pl rows n bo arr tx log builder msg fence first x x z Move(Yh6D bs pl rows n bo arr tx log builder msg fence first x x(Tables x Old)eq_refl))as(Rz&Peers).
intros Rx;exact(Y57 x x z bs pl rows n bo arr tx log builder msg fence first(Tables x Old)Rz Peers(proj1(proj2 Move)) (conj Rx(fun _ _=>eq_refl))). }
split.
+exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Move Gx).
+exact(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
- intros site f args x p ls rt v z Name At Here(Px&Re)En Call0 Bound.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px En Call0 Bound)as(Pz&Ext).
exact(conj Pz(YzP s x z bs tx msg Re Ext)).
- split;[|exact(YyV s h bs tx msg Eq)].
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Initial)|].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfb7)by(right;now left).
split.
2:{ intros Rs.
refine(proj1(Yh6K op Kind main start s t ev rec bs pl rows n bo arr tx log builder msg fence first
Live Site Fetch M Fe Gap Lo _ Call)).
intros h y r Hit Eq Run Good.
destruct(Body h y r Hit Eq Run Good)as((_&Old) &Ext).
exact(conj(Tables y Old)(Ext Rs)). }
set(Q:=fun y:state 64 F=>Inv y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=YaZ s(n2w op)).
pose proof(YiN main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl s ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(proj1(proj1(Body h y r Visit Eq Eval Good)))|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t Fin).
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z last Mz Dom Be Keys _ _ Qz).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar(Yag true)allow _(YmF,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+intros q Bound;apply Words;lia.
Qed.
End Layout.
End QbqT.
Module QbqU.
Import asm.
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
Import Qmf QaB Qjt Qwc Qqz QbN8 QbHN Qar QY QT QU QC1 Qcx QZ Qap QaF QQ QbO Qbl Qac Qby Qbm Ql9 QN Qas QcY QhO Qae Qcp Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Lemma Yh6N {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before Low O After Init.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(YfyS head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152)
(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yh6O {F}(head s t:state 64 F)ev r hp addr c ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yi guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before Low O After Init.
change(evaluate(Seq(If YJj YY5 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YJj YY5 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJj eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc5 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u Inner).
exact(Yh6N head en fin ev r hp addr rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Ev S168(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit Before Low O After(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma Yh6P {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b c ck head buf cell dir floor packet stop:mapped s ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros M(N&Ix&LF&LH)Addr C E Before Low O After Init.
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t Ft).
exact(Yh6O head en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act S168(YhF s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)Before Low O After(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
Qed.
End QbqU.
Module QbqV.
Import asm.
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
Import Qjt QbXn Qwc Qqz QbqU Qar QY QT QU Qcx QZ QaD QQ QbO Qab Qao QJ Ql9 QN Qas SiteTracker Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma Yh6Q(head h x z:state 64 F)cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->w2n log<=floor ->w2n log<=w2n arr+128 ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros M B At Here En Run Low Ord Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
exact(Yh6N head y z ev a hp _ v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before Low Ord ltac:(lia)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Old)).
Qed.
End Warm.
End QbqV.
Module QbqW.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qjt Qhe Qbk5 Qbk6 QbhM Qbih Q6P QHV Qwc Qee Qb6 Qbip Qqz Qyq QiA Qar QT QU Qan QaF Qaj QaD QgB QQ Qa6 Qab Qai Qao QJ Qac Qaa QN SiteTracker QG QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yh6R input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>Ynj o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->YfB o bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpK input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
intros Packet PL O BA Low SP Nib OriginHead Gx.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
destruct(Y7i o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows&Cache).
destruct Key as[Sep|New].
- assert(Mode:Yd6 y bs tx key).
{ destruct Sep as[LowKey|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first key I LowKey)|now left]. }
destruct(Yf5 y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
exact(Ygrm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(Ylf y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
refine(proj1(Ygrw input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End QbqW.
Module QbqX.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe Qjt Qjp QbMi Qbk5 Qbk6 QbXn QhH Q6P QbTm Qwc Qqz Qyq QiA Qar QT QU Qan Qr8 QZ QaF Qaj QaD QgB QQ QbO Qab Qai Qao QJ QaV Qac Qaa QN SiteTracker QG QdX Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yh6S input ctxt s0 k sys head cell dir floor packet stop(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>Ynj o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
(exists ws item items,Ycf o ws bs/\Ygu0 o bs pl bo tx log msg fence items item/\
Ybw o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\
YbG o ws item kb bs pl rows n bo arr tx log builder msg fence first) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(YaO _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
intros(ws&item&items&Placed&Gap&Seed&Prefix)PL O BA Low SP Nib OriginHead Init.
assert(Mid:Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y).
{
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item items Placed Gap Seed Prefix)as(Rows&Cache).
exact(proj1(YgJo input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first(n2w 0)address lo items target _
D M0 Sys At U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Init)Rows PL Before After O BA Low SP Nib OriginHead Kp Kb eq_refl B ltac:(lia))). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y _ My);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem Yh6T input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>Ynj o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->YfB o bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq At Here En Run Old Packet PL O BA Low SP Nib OriginHead Init.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yh6S input ctxt s0 k sys head cell dir floor packet stop y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Run(Y7i o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))PL O BA Low SP Nib OriginHead(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Init)).
Qed.
End QbqX.
Module QbqY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaQ Qae QaH Qaq QZ QY Qbj3 Qqz Qd6.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qaq.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import Qaz Qas Qbq Qcp QaA.
Import Qr1 QjS Qb9 QeQ Qbd Qa9 QeI Qd6 Qaq Qlx Qb8V Qbh QaI Qcj QaxY.
Lemma Yh6U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YqX s t bs tx msg.
Proof.
intros Lay Pt Grow D B K Reads;split.
- refine(YgsI s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Grow D B Reads _).
intros a[I|[I|[I|(r&b&len&In&Peer&Seg&C)]]];apply K;
[now left|right;now left|right;right;now left|right;right;right;exists r,b,len;auto].
- pose proof Lay as(_&_&_&_&_&_&Fit&Top&_).
pose proof(w2n_lt hp).
intros i I;unfold Yj;apply K;right;right;left;unfold YB.
destruct I as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbqY.
Module QbqZ.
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
Import Qij QcI Qbk5 QbkT QbXS QbWX QbkU QbkV QbkS QbSD Q6P Qbgy Qyq Qar QY QT Qag Qa2 Qap QfQ QaF QaD Qd6 QQ Qab QJ Qm3 QN Qaq QG Qae QZ Qwc Qb8L QbWZ QbP QmA Qea Qvv QbqY Qqz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Theorem Yh6V input ctxt s0 k head cell dir floor packet stop s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->Ycu s ev rec ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YZ7 s x bs pl rows n bo arr tx log builder msg fence first ->Step x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqX x t bs tx msg.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run PL BO(Pair& (Warm&Fields) &Early).
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgOd x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Ygur input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After(proj1(proj1 Packet)ev E) (Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;refine(YZl input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim ltac:(lia)_ Run).
refine(Yguo s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size SmallCap Heap.
pose proof(proj1(proj1 Packet)ev E l data cap Slot Data Size SmallCap Heap)as(Above&_);left;lia. }
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh6U x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf2x x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+exact(YbI _ _(Ybx(strlit "bal_accounts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros[].
*exact(YbI _ _(Ybx(strlit "bal_idx_stor")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbI _ _(Ybx(strlit "bal_idx_accts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrv x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhK x t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End QbqZ.
Module Qbqa.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbk5 QDc Qbk6 QbYO QbkR QbqZ Qwc QbXf Q6P QbhV Qee Qb6 Qyq QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG.
Import QbqY Qqz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yh6W input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqX x z bs tx msg.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygun input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
refine((fun result=>conj(proj1 result)(YzP x y z bs tx msg(YyV x y bs tx msg eq_refl)(proj2 result)))
(Yh6V input ctxt initial k head cell dir floor packet stop s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Layout Good _(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Call PL BO(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
intros _ owns Rt;exact(Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End Qbqa.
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
Import QcI Qbk5 QbkV QfM QbSD Q6P QHf Qyq QEP Qar Qn9 QaF QaD QkZ Qd6 QeN QaI Qm3 QaR QN Qaq Qae QY QZ Qwc Qb8L QbP QmA Qea Qvv QQ QbqY Qqz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
 
Theorem Yh6X {F} head cell dir floor packet stop(start s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb(X:word 64->N->Prop)cursor top:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YF s ev ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcJ s ev base len/\w2n msg+176<=w2n base/\
exists owns,Y7 x bs tx msg fence first owns/\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a) ->mapped x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqX x t bs tx msg.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame Mx PL BO(Pair& (Warm&Fields) &Early).
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ytc x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YB in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YB in J;lia].
destruct(YfIc x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybd x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y1l x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y1l x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y1l x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;apply Frame;[lia|intros b k Seg;destruct(Owned b k Seg)as(_&Above&_);left;lia]. }
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh6U x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf2x x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrv x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(YhK x t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply LK;right;left;unfold YB;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End Qbqb.
Module Qbqc.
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
Import QbXV QbYS Qbk3 Qbk5 QDc Qbk6 Q6P Qbqb Qwc Qb6 Qyq Qd0 Qcs QY QT Qa2 QDA Qcc Qap QfQ QaF QaD QAK QQ Qiw Qab Qbl Qao QJ QeN Qkk QN Qip SiteTracker QcY QhO Qae Qam.
Import QbqY Qqz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yh6Y {F} head cell dir floor packet stop(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=fun u=>Ynj s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Yb8 s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqX x t bs tx msg.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run PL BO Gx.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(YGG(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYQ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine((fun result=>conj(proj1 result)(YzP x y t bs tx msg(YyV x y bs tx msg eq_refl)(proj2 result)))
(Yh6X head cell dir floor packet stop start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb(Yev s ev)cursor top
Es After Layout Packet(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Py Pt Al(conj More Cap)D Byte _ _ _ My PL BO(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "bal_accounts")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "bal_idx_stor")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "bal_idx_accts")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya4 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygtx s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End Qbqc.
Module Qbqd.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbqc Qwc QbYP Qbk5 QDc QbYO QbkR QbXf Qb83 Q6P QbhZ QbhV QbhX Qee Qb6 Qbhd Qyq Qty QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa Qm3 QN QdC SiteTracker QG.
Import QbqY Qqz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yh6Z input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YrE msg tx s ->Yf9 s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqX x z bs tx msg.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygun input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygpi input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh6Y head cell dir floor packet stop boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call PL BO Gx).
Qed.
End Qbqd.
Module Qbqe.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW QbqO Qcp QeQ Qbd Qa9 Qac QnK Qgl QaH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yh6a {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall base off, (base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160)) ->Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r.
Proof.
intros R M Run base off Peer.
pose proof R as(h&os&fs&ws&_&_&_&_&_&_&_&_&BG&_&Bl&_).
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ os YaF Bl Mem)as(pre0&item0&post0&_& (Slot&_)).
destruct(YoV s t bs _ ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(Ycm s en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&Bs&Ts&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybn en bs _ old YaF Block Mem)as(pre&item&post&Eo& ((_&Cell) &_)).
unfold Yj in Cell;rewrite(f_equal(@memory _ _)Entry:memory en=memory s)in Cell.
pose proof(proj2 Slot)as Field;unfold Yj in Field;rewrite Field in Cell;injection Cell as Id.
unfold Ya in T;rewrite Id in T.
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group item It)as(Ready&Away).
pose proof(Ykr en fin hp item key(n2w 1)rv Ready H Lim Me T K V Body)as W.
assert(Keep:forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Own C;destruct(Bounds b len Own)as(L&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len a L Size End(proj1(Yfk _ _)Away b len Own)C). }
split.
- unfold Yj;destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros floor r S Tr.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yeq s t floor r Tr D B).
assert(Bind:Yj en base off=Word(Yx r)).
{ unfold Yj;rewrite(f_equal(@memory _ _)Entry:memory en=memory s);exact S. }
assert(Side:List.In r fresh \/List.In r warm).
{
 
assert(Side:exists spec items,
(items=fresh \/items=warm) /\record_offset spec=off/\
exists specs,List.In spec specs/\List.Forall2(YaR en base)specs items).
{ destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
- exists(Build_record_table 8 20 24 32),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[now left|exact Tx]]].
- exists(Build_record_table 40 52 56 8),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[cbn;auto 10|exact Tx]]].
- exists(Build_record_table 152 20 24 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[now left|exact Warm]]].
- exists(Build_record_table 160 52 56 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[right;now left|exact Warm]]]. }
destruct Side as(sp&items&Which&Off&specs&Member&Rows).
destruct(Ybn _ _ _ _ sp Rows Member)as(p&q&rest&E& ((_&Read) &_)).
assert(I:List.In q fresh \/List.In q warm)by(destruct Which as[->| ->];[left|right];rewrite E;apply in_elt).
assert(Iq:List.In q((old++fresh)++warm))by(destruct I;apply in_or_app;[left;apply in_or_app;auto|auto]).
rewrite Off,Bind in Read;injection Read as Eq.
rewrite(Ya8 en floor hp r q(proj1(Yib s en _ _ Entry Tr)) (proj1(proj1 Group q Iq))Eq);exact I. }
assert(Ir:List.In r((old++fresh)++warm))by(destruct Side;apply in_or_app;[left;apply in_or_app;auto|auto]).
assert(Ne:Yx item<>Yx r).
{ intro Same.
assert(Cut:(old++fresh)++warm=pre++item::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh++warm))(Yx item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto. }
intros b len x Seg C.
destruct(proj1(proj1 Group r Ir))as(L&_&St&Rep).
destruct(Ycw en hp _ _ _ _ Rep L St b len Seg)as(Low&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len x Low Size End(proj1(Yfk _ _)(proj2 Group item r It Ir Ne)b len Seg)C).
Qed.
End Qbqe.
Module Qbqf.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW QbqO Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Lemma Yh6b {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->Yj s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->forall base off,YYt bs tx msg base off ->(off=8 \/off=40 ->record_offset sp<>off) ->Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Sp Field M T Body.
destruct(Ybn _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YV b len c k) ->YB b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yaw(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ykr s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(Yfk _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(YvN s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YB,YV in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
intros base off P Apart;split.
- unfold Yj;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+apply(Owned bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yeq s t h r Tr D B).
pose proof(Yh6B s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Ne:Yx item<>Yx r).
{ destruct Loc as[Old|[(Fresh&spec&Member&E& ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YMR _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yx(old++pre0))(map Yx rest0)(Yx item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ rewrite E;apply Apart;destruct P as[(Q&_)|[(_&A)|(Q&_)]];try rewrite Q in*;lia. }
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
rewrite map_app in ND;pose proof(proj1(YMR _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yf59 s tx _ _ Tx(proj2(YMR _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yx(old++pre0))(map Yx(rest0++warm))(Yx item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma Yh6c {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->record_offset sp<>8 ->record_offset sp<>40 ->Yj s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yh67 s t bs tx msg.
Proof.
intros R Sp Not8 Not40 Field M T Body base off Peer.
refine(Yh6b s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp Field M T Body base off Peer _).
intros[->| ->];assumption.
Qed.
Lemma Yh6d {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->record_offset sp=64 ->Yj s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yh67 s t bs tx msg.
Proof.
intros R _ Sp Off.
exact(Yh6c s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp ltac:(lia)ltac:(lia)).
Qed.
End Qbqf.
Module Qbqg.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ QbqO QbqP Qfq QaH Qby Qb8V Qlx Qbqe Qbgv Q9Q QbqR Qbqf Qeb QNG QPA Qn5 Qgl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yh6e {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:let RM:=fun x=>Yao x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->Yoo origin s bs tx msg ->
(RM t/\Yoo origin t bs tx msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run(Reads&Pins).
assert(Post:RM t/\YZP t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(Ydbt s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(YdcV phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).
pose proof R0 as(h0&os&fs&ws&H0&_&_&_&_&_&_&_&_&TG&_&Tx0&_).
destruct(Ybn s tx tx_rows fs(Build_record_table 8 20 24 32)Tx0(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)TG Slot K Run)as(en&fin&rv&Tab&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 8=Word(Yx item)).
{ change(Yj(Yl en)tx 8=Word(Yx item));rewrite Entry;exact(proj2 Slot). }
pose proof(Yh6b en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)_ rv(Ycm s en bs pl rows n bo arr tx log builder msg fence first Entry R0) (or_introl eq_refl)Cell Me Tab(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj Key(conj V Body))))))as Keep.
assert(P:forall base off,YYt bs tx msg base off ->off<>8 ->Yj t base off=Yj s base off/\
forall h r,Yj s base off=Word(Yx r) ->YaP s h r ->YaP t h r).
{ intros base off Kind N.
destruct(Yh6A s en bs tx msg Entry base off Kind)as(E&A).
destruct(Keep base off Kind ltac:(cbn[record_offset];intros;lia))as(B&C).
destruct(Yh6A fin t bs tx msg Exit base off Kind)as(D&F0).
split;[now rewrite D,B,E|].
intros h r Sl Tr;apply(F0 h r);[now rewrite B,E|apply(C h r);[now rewrite E|exact(A h r Sl Tr)]]. }
split.
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct Reads as((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,YYt bs tx msg base off ->off<>8 ->Yj s base off=Word(Yx r) ->YaP s h r ->Yj t base off=Word(Yx r) /\YaP t hp r).
{ intros base off h r Kind Ne Sl Tr.
destruct(P base off Kind Ne)as(E&Transfer).
pose proof(Transfer h r Sl Tr)as Post.
rewrite<-E in Sl.
pose proof(Yh6B t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Sl Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Sl(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->YjQ s msg off ->YjQ t msg off).
{ intros off Km L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Sl&Tr);exists r;exact(Move msg off h0 r(or_intror(or_intror(conj eq_refl Km)))ltac:(destruct Km;lia)Sl Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YYt;auto 7)ltac:(lia) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+exact PostIndex.
+destruct(Move bs 72 hb b ltac:(unfold YYt;auto 6)ltac:(lia) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))ltac:(destruct I;lia)));exact(Pins off I).
Qed.
End Qbqg.
Module Qbqh.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ QbqO QbqP Qfq QaH Qby Qb8V Qlx Qbqe Qbgv Q9Q QbqR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yh6f {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Ygz s bs addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros R0 R Ready M K Run(Reads&Pins).
pose proof(Yh6a s t bs pl rows n bo arr tx log builder msg fence first ret R0 M Run)as P.
split.
{ pose proof(YgoV s t bs pl rows n bo arr tx log builder msg fence first addr ret R0 Ready M K Run)as PostIndex.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
pose proof R0 as(h0&_&_&_&H0&_).
destruct Reads as((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,((base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160))) ->Yj s base off=Word(Yx r) ->YaP s h r ->Yj t base off=Word(Yx r) /\YaP t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh6B t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group(or_intror Kind)Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->YjQ s msg off ->YjQ t msg off).
{ intros off Km L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Slot&Tr);exists r;exact(Move msg off h0 r(or_intror(conj eq_refl Km))Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(auto 6) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+destruct(Move tx 8 ha a ltac:(auto 6) (proj2 Sa)Ra)as(S&T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+exact PostIndex.
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(conj eq_refl I))));exact(Pins off I).
Qed.
End Qbqh.
Module Qbqi.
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
Import Qeb QaB QbXs Qcy Qar QU2 QgT QML QiQ Qac Qjh QbVA QbXr Qty Qea QT QU Qan Qr8 Qaj QaD QOL QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qaa Qbh QaI QNe QN QG Qbqg Qbqh QbqR QbqP QbMe Qb9 Q9Q Qgl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>Yoo origin x bs tx msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.
Lemma Yh6g(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(pinned_frame origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycm s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(Yio s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7B mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcR mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(pinned_frame origin s mark bs tx msg Entry Init)as Pm.
assert(Ready:Ygz mark bs key).
{ pose proof(proj1(proj2(proj1 Pm)))as Reads.
pose proof Tm as(hp&_&_&_&H&Al&_).
destruct(YfxX mark bs key hp H Al(Yio s mark bs key Entry Phase))as(tab&Slot&h&r&Ph&Addr0&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya8 mark h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
}
pose proof(Yh6f origin mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Tz Ready Mm Key Write Pm)as Pz.
destruct(Witness before done_ ret AtWitness(Ycm marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)Read(pinned_frame origin marked before bs tx msg Next Pz))as(_&End).
exact(pinned_frame origin done_ t bs tx msg Exit End).
Qed.
Lemma Yh6h(s t:state 64 F)key ret:reached root start(Yi guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmT(Yi guestFn_get_account_optional)).
destruct(YaD(YdZ 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yh6e origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(YZS s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(pinned_frame origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycm u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yh6e origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(pinned_frame origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(YZS mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yio u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yh6g marked last key value AtBlock(proj1 C)BlockZ(YDM mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(pinned_frame origin last t bs tx msg Exit D).
Qed.
End Account.
Theorem Yh6i origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(Yh6h bs pl rows n bo arr tx log builder msg fence first origin(Yi guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y57 origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbqi.
Module Qbqj.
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
Import Qbe Qbqi QbqR QbqO QbYf QCu QT QU Qan Qaj QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qaa QXZ QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Theorem Yh6j origin input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->YeW en bs key ->Ya en(strlit "addr")key ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Yoo origin en bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YrT en y bs tx msg fence first).
{ refine(Yqg en x y bs tx msg fence first(YvM en x _ _ _ _ _ eq_refl)_).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YgUW input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key(account_key_phase_frame true en x tx key eq_refl Kp)
(Yio en x bs key eq_refl Kb)eq_refl(YRx en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
intros Pins.
pose proof(proj1(Mid _ RM))as Ry.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yh6i origin input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key(account_key_phase_frame true en x tx key eq_refl Kp)
(Yio en x bs key eq_refl Kb)eq_refl(YRx en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)
(pinned_frame origin en x bs tx msg eq_refl Pins))as Py.
lazymatch goal with|- Yoo _ ?fin _ _ _=>exact(Y57 origin y fin bs pl rows n bo arr tx log builder msg fence first Ry(YRx y fin bs pl rows n bo arr tx log builder msg fence first Ry Data Dom Byte)
(Yh69 y fin bs tx msg(f_equal fst Data)Dom Byte)Dom Py)end.
Qed.
End Qbqj.
Module Qbqk.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ QbqO QbqP Qfq QaH Qby Qb8V Qlx Qa3 QajH QQW Qme Qd6 QbqR Qb8d Qbiu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yh6k {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->YaP s hp r ->YYu hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros(H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Gr&_&Bnd)IrG Tr RQ M T K V Run(((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak) &Pins).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=(old++fresh)++warm)in*.
destruct(Ygs3 s t r hp key value ret Tr H Al Lim RQ M T K V Run)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Rq:forall q,List.In q G ->forall segbase k,YZ q segbase k ->88<=w2n segbase/\24<=k/\w2n segbase+k<=w2n hp).
{ intros q I segbase k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(Ycw s hp _ _ _ _ Rep Bq Wide segbase k Sg). }
assert(SF:forall segb len x,88<=w2n segb ->24<=len ->w2n segb+len<=w2n hp ->Yaw(fun segbase k=>segbase=segb/\k=len)r ->YB segb len x ->memory t x=memory s x).
{ intros segb len x B1 B2 B3 Ap C.
exact(Ykr s t hp r key value ret(proj1 Tr)H Lim M T K V Run segb len x B1 B2 B3(proj1(Yfk _ _)Ap segb len(conj eq_refl eq_refl))C). }
assert(OwnK:forall segb len x,owns segb len ->YB segb len x ->memory t x=memory s x).
{ intros segb len x Ow C;destruct(Bnd segb len Ow)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2(proj1 Gr r IrG)segb len c0 k0 Ow Sr). }
assert(RowK:forall q segb len x,List.In q G ->Yx q<>Yx r ->YZ q segb len ->YB segb len x ->memory t x=memory s x).
{ intros q segb len x Iq Nq Sg C;destruct(Rq q Iq segb len Sg)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2 Gr r q IrG Iq(fun E0=>Nq(eq_sym E0))segb len c0 k0 Sg Sr). }
split.
2:{ intros off I;rewrite<-(Pins off I);unfold Yj;apply(OwnK fence(w2n first-w2n fence));[right;auto|].
unfold YB;destruct I as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall base off h q,YYt bs tx msg base off ->Yj s base off=Word(Yx q) ->YaP s h q ->exists z,Yj t base off=Word(Yx z) /\YaP t stop z/\
Yx z=Yx q/\Yau z=Yau q).
{ intros base off h q Kind Slot Row.
assert(Cell:Yj t base off=Yj s base off).
{ unfold Yj;pose proof(w2n_lt hp);destruct Kind as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
- apply(OwnK bs 80);[left;left;left;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by lia;lia]. }
pose proof(Yh6B s bs tx msg old fresh warm base off h q hp _ Bl Tx W Gr Kind Slot Row)as Loc.
assert(Iq:List.In q G).
{ destruct Loc as[J|[(J&_)|J]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
destruct(classic(Yx q=Yx r))as[E|Ne].
- assert(q=r)by exact(Ya8 s h hp q r(proj1 Row)(proj1 Tr)E).
subst q;exists r';rewrite Cell,Slot,Ea;auto.
- exists q;split;[now rewrite Cell|split;[|auto]].
apply(YXg t hp stop q);[|exact(proj1 Span)].
apply(Yeq s t hp q(conj(proj1(proj1 Gr q Iq))(proj2 Row))Dom Byt).
intros x len y Seg C;exact(RowK q x len y Iq Ne Seg C). }
assert(Link:forall off,YYt bs tx msg msg off ->YjQ s msg off ->YjQ t msg off).
{ intros off Kind L top Ptr;unfold Yo in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
destruct(L hp H)as(z&Slot&R);destruct(Move msg off hp z Kind Slot R)as(q&S&P&_);exists q;auto. }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YYt;auto 6) (proj2 Sc)Rc)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|split;[exact P|]]].
rewrite D,E;exact Wc.
- split.
+destruct(Move tx 8 ha a ltac:(unfold YYt;auto 6) (proj2 Sa)Ra)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|split;[exact P|]]].
rewrite D;exact Wa.
+destruct(Move bs 72 hb b ltac:(unfold YYt;auto 6) (proj2 Sb)Rb)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|split;[exact P|]]].
rewrite D;exact Wb.
- apply Link;[unfold YYt;auto 6|exact Aa].
- apply Link;[unfold YYt;auto 6|exact Ak].
Qed.
Lemma Yh6l {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->YaP s hp r ->YoU(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcX(table_arrays_at r))(table_stride r)key(Yau r) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros Lay Member Tr Key.
exact(Yh6k origin s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret
Lay Member Tr(or_intror Key)).
Qed.
End Qbqk.
Module Qbql.
Import asm.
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
Import QaA Qjt QCu Qb6 QbXl QbN7 Qar QY QT QU Qcx QZ QQ QbO QSw Qac QiI Ql9 QN Qas Qae Qcp Qad.
Import QbqO QbqR Qbqk QaI FirstDirectRows.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Lemma Yh6m {F}(origin s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b rv:mapped s ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(YgS3 s t ev a _ rv Fr M Act S168 Addr E)as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(pinned_frame origin s t bs tx msg Frame).
- intros Pins;apply(pinned_frame origin fin t bs tx msg End).
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Start;exact M).
assert(Pe:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Start;exact Hp).
assert(Slot:Yj entry msg 152=Word(Yx a))by(change(Yj(Yl entry)msg 152=Word(Yx a));rewrite Start;exact S152).
pose proof(YhF s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yau a<=dimword 64)by(now rewrite Bytes).
assert(Rt:Yao entry bs pl rows n bo arr tx log builder msg fence first)by(exact(YhM s entry _ _ _ _ _ _ _ _ _ _ _ _ RM(f_equal(@memory 64 _)Start)(f_equal(@globals 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start))).
destruct Rt as(h&u&v&w&L).
pose proof L as(H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Gr&_).
unfold Yo in Pe,H;rewrite Pe in H;injection H as<-.
refine(Yh6k origin entry fin bs pl rows n bo arr tx log builder msg fence first hp u v w a _ _ ret L _ Re(or_introl(conj Hi Width))Me T K V SetCall(pinned_frame origin s entry bs tx msg Start Pins)).
destruct(Yh6B entry bs tx msg u v w msg 152 hp a hp _ Bl Tx W Gr(or_intror(or_intror(conj eq_refl(or_introl eq_refl))))Slot Re)as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
Qed.
End Qbql.
Module Qbqm.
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
Import Qeb QbXs Qbbb QT QU Qan Qaj QOL QQ QbS Qab Qai QJ QnS Qaa QaI QNe QN Qas QG QaQ Qbq QaW QY Qae QbqO QbqP Qbqh QbqR Qbqk Qgl Qac Qbh QGl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Yh6n origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(fun x=>Yoo origin x bs tx msg)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(pinned_frame origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&TG&_).
pose proof Kx as(_&item&_&Slot&_).
destruct(Ylk x y 8 "addr" tx(Yx item)addr(proj1 Mx)TG Slot A Mark)as(en&fin&ret0&Tab&Key&V&Entry&Body&Exit).
destruct(Ycm x en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp&old&fresh&warm&Lay).
destruct(YnK x en tx 8 20 addr Entry Kx)as(h&q&H&Sq&Tr&Wq&Q).
pose proof Lay as(Ptr&_&_&_&_&_&_&_&_&_&Bl&Tx&Wa&Gr&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof(proj2 Sq)as Fld;change(Yj(Yl en)tx 8=Word(Yx q))in Fld.
rewrite Entry in Fld;change(Yj x tx 8=Word(Yx q))in Fld.
rewrite(proj2 Slot)in Fld;injection Fld as Same;rewrite Same in Tab.
apply(pinned_frame origin fin y bs tx msg Exit).
refine(Yh6l origin en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm q addr(n2w 1)ret0
Lay _ Tr Q _ Tab Key V Body(pinned_frame origin x en bs tx msg Entry I)).
+pose proof(Yh6B en bs tx msg old fresh warm tx 8 hp q hp _ Bl Tx Wa Gr(or_intror(or_introl(conj eq_refl(or_introl eq_refl)))) (proj2 Sq)Tr)as L.
destruct L as[L|[(L&_)|L]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
+change(mapped(Yl en));now rewrite Entry.
- intros x y addr v R T Mx(hp&q&H&Sq&Tr&Wq&Q)A Mark I.
refine(Yh6f origin x y bs pl rows n bo arr tx log builder msg fence first addr v R T _ Mx A Mark I).
exists hp,q;exact(conj H(conj Sq(conj Tr(conj Wq(or_intror Q))))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y57 origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbqm.
Module Qbqn.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjh Qhe Qbqi QHV QbqP QbqR Qee QbYf QCu QbhO Qbqm QT QU Qan QgB QbS Qai QJ Qaa Qbh QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh6o(origin:S)input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yi guestFn_get_account in
let Tables:=fun u:S=>Yao u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yoo origin s bs tx msg ->Tables t/\Yoo origin t bs tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time Pins.
set(R:=fun u:S=>Tables u/\Yoo origin u bs tx msg).
refine(YMa input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I Pins)_ _ _ _ Call).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh6D bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(pinned_frame origin u w bs tx msg Frame Read)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YIn u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
split;[exact Post|].
exact(Y57 origin u w bs pl rows n bo arr tx log builder msg fence first Live Post(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first u w hp Live Post Before Dom Byte(fun a _=>Keep a)))Dom Read).
- intros en last rv At Fr Ad(L&Read)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
pose proof(proj1 Read)as(Cache&Ix&_).
destruct Key as[Key|Created].
+assert(Mode:Yd6 en bs tx key).
{ destruct Key as[Low|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first key(conj L(conj Cache Ix))Low)|now left]. }
destruct(Yf5 en bs tx key Ix Mode)as(Tx&Bl).
split.
*exact(proj1(YgUW input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh6i origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
+destruct(Ylf en bs tx msg fence first key(Yca s en _ _ _ _ _ _(fun X V=>proj1(YvM s en bs tx msg fence first Fr X V))Created)Ix)as(Tx&Bl).
split.
*exact(proj1(YgpR input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
*exact(Yh6n origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
Qed.
End Qbqn.
Module Qbqo.
Import asm.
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
Import extra.
Import alignment.
Import Ast HostMemory.
Import Qjh Qjt Qbqj QbXn QCd QbhM Qbql Qbqn QbqR Qee Qb6 QiA Qar QT QU Qan QZ QgB QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN SiteTracker QG Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Section WarmRead.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Lemma Yh6p origin(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yoo origin x bs tx msg ->Yoo origin z bs tx msg.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh6m origin y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Run(pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
End WarmRead.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yh6q origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yoo origin x bs tx msg ->Yoo origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B At Here En Run Bound Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 y bs tx(ev+n2w 240)%w(proj2(proj2 I))(or_introl(conj Hi Fit)))as(Tx&Bl).
exact(Yh6j origin input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))U P Run Bound Sponge _
Tx Bl eq_refl(proj1 I) (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
Theorem Yh6r origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yoo origin x bs tx msg ->Yoo origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpK input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
exact(proj2(Yh6o origin input ctxt s0 k y z key lower bs pl rows n bo arr tx log builder msg fence first v
D(Yn _ _ _ _ _ _ Sys Path)U P(proj1 I)A(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)Key)Sponge Run Bound(pinned_frame origin x y bs tx msg eq_refl Old))).
Qed.
End Qbqo.
Module Qbqp.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbk4 Qbk7 Qbk8 Qbk6 Qbk9 Qee Qyq Qar QT Qfa Qan QaJ Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac QN SiteTracker QG.
Import QbkQ Qty Qb83 Qbk5 QbkX Q6P Qbka QbqT QbqV QbqW QbqX Qwc QdX Qbqa Qbqd Qbqo Qqz QbqR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Definition destruct_move_site sys lower:Prop:=forall h site args x body ls rt v z,reached(Yi guestFn_process_unchecked_system_transaction)sys opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->G x ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\YqX x z bs tx msg.
Theorem Yh6s input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrE msg tx s ->Yf9 s tx ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->destruct_move_site sys lower ->G t/\YqX s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run PL O BA Low SP Nib OriginHead FP FB Gs Mut.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(Yh6M s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After head cell dir floor packet stop main sys t lower ev rec
M(proj1 St)Site Fetch Fr Gap(YcE s ev rec St)Time _ _ Gs Run).
2:{ intros x Old.
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))as(ws&item&items&Placed&Gap0&Seed&Prefix).
destruct(Old ws item items Placed Gap0 Seed Prefix)as(_&_&_&_&hp&o&f&w&Lay&_).
exists hp,o,f,w;exact Lay. }
intros h site f args x body ls rt v z Hit Eq Name At Here(Gx&Old)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
assert(Post:G z/\YqX x z bs tx msg).
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- split.
2:{ intros R;exact(Yh6p s bs pl rows n bo arr tx log buf msg fence first x h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call(conj R(fun _ _=>eq_refl))). }
exact(Yh6Q s bs pl rows n bo arr tx log buf msg fence first Before After head h x z cell dir floor packet stop
root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low ltac:(lia)Gx).
- split.
2:{ intros R;exact(Yh6q x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh At Here En Call Bound(conj R(fun _ _=>eq_refl))). }
exact(Yh6T input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq At Here En Call Old Packet PL O BA Low SP Nib OriginHead Gx).
- split.
2:{ intros R;exact(Yh6r x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh Eq Loc Order At Here En Call Bound(conj R(fun _ _=>eq_refl))). }
exact(Yh6R input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old Packet PL O BA Low SP Nib OriginHead Gx).
- exact(Mut h site args x body ls rt v z Hit Eq At Here Gx Old En Call Bound).
- exact(Yh6W input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx).
- exact(Yh6Z input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx). }
split;[split;[exact(proj1 Post)|]|exact(proj2 Post)].
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygu6 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygu4 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygu5 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygum input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yguu input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygux input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qbqp.
Module Qbqq.
Import Qcz QdD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QaA QbMX Qjp Qhe QbVB Qee QbjO QbjP Qbd Qar QT QU Qan Qr8 Qaj QaD QgB QaH QQ Qa9 Qai Qbs QJ Qb8 QeI Qb9 Qaa Qain QaI QN QdC Qas QG QaQ Qae Qbq QaW Qcp Q7J Qwc Qbih Qbip QdX.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Theorem Yh6t input ctxt s0 k head cell dir floor packet stop sys y z v lower bs pl rows n bo arr tx log buf address msg fence first lo items key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybv y bs pl rows n bo arr tx log builder msg fence first ->Ya y(strlit "addr")key ->Ycv bs tx msg fence first y key ->R y ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder R Sys Path U P Run Bound Sponge Before After(Tables&Ix&_)A Key Rows PL O BA Low SP Nib OriginHead Gy.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct Key as[Sep|New].
- assert(Mode:Yd6 y bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key(conj Tables Ix)Small)|now left]. }
destruct(Yf5 y bs tx key Ix Mode)as(Kp&Kb).
exact(Ygrm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(Ylf y bs tx msg fence first key New Ix)as(Tx&Bl).
refine(proj1(Ygrw input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qbqq.
Module Qbqr.
Import Qcz QdD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjp QbXY QbYb QbXV QbhP Qhe QbhR QbkL QbkM Qbk4 Qbf3 Qbk6 QSa QfM Qee QbXU QbYf QCu Qb6 Qyq Q7J QbkO QKp QEP Qar QT QCZ QU QcR Qan Qaj Qvc Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Qaf QJ Qb8 Qaa QN QdC QG Qaz Qbv Qam QCI QbLq Q1Y Qbk5 Qah QaF Qwc Qbqq Qbqb Q6P Qqz QdX QbP QY.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import Qqz QbqO QbqR QbqP Qbqn Qbh QaI Qac.
Lemma Yh6u {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao x bs pl rows n bo arr tx log builder msg fence first ->Yao y bs pl rows n bo arr tx log builder msg fence first ->Yh67 x y bs tx msg ->memaddrs y=memaddrs x ->YqX x y bs tx msg.
Proof.
intros Rx Ry Peers D R.
exact(Y57 x x y bs pl rows n bo arr tx log builder msg fence first Rx Ry Peers D(conj R(fun _ _=>eq_refl))).
Qed.
Theorem Yh6v head cell dir floor packet stop ev input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YF origin ev ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G en ->
(forall u last rv key,reached move en(Yi guestFn_modify_state_commit)u ->Step u ->R u ->G u ->Ya u(strlit "addr")key ->Ycv bs tx msg fence first u key ->evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return rv),last) ->G last/\YqX u last bs tx msg) ->G fin/\YqX en fin bs tx msg.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap G Ev Packet PL O BA LowFloor SP Nib OriginHead FP FB Ge Commit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(Q:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->G y).
assert(LiftG:forall x,mapped x ->G x ->Q x).
{ intros x Mx Gx y Same Dom Byte.
refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte _ _ _ Gx).
- intros;now rewrite(f_equal snd Same:globals y=globals x).
- now rewrite(f_equal snd Same:globals y=globals x).
- intros;now rewrite(f_equal fst Same:memory y=memory x). }
set(P:=fun x=>YqX en x bs tx msg/\ Q x/\ Step x/\ R x/\ YLu en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qjp.YbG origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->Qb8.Yba start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin ->G fin/\YqX en fin bs tx msg)by(intros(E&Qf&_);exact(conj(Qf fin eq_refl eq_refl eq_refl)E)).
apply Done.
apply(Yguj en fin P value M(conj(YyV en en bs tx msg eq_refl)(conj(LiftG _ M Ge)(conj Initial(conj Live(YuW en en bs tx msg fence first eq_refl eq_refl eq_refl))))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Replay&Qx&Old&Tables&Word);split.
{ refine(YzP en x y bs tx msg Replay _).
exact(Yh6u x y bs pl rows n bo arr tx log builder msg fence first(proj1 Tables)
(proj1(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables))
(Yh69 x y bs tx msg(f_equal fst Same)Domain Byte)Domain). }
split.
{ intros z A B C;exact(Qx z(eq_trans A Same)(eq_trans B Domain)(eq_trans C Byte)). }
split.
{ apply(Y7P origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YDK en x y bs tx msg fence first Word(YuW x y bs tx msg fence first Same Domain Byte)).
- intros x(_&_&_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Replay&Qx&Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ pose proof(YIn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Frame)as Post.
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(YzP en x y bs tx msg Replay(Yh6u x y bs pl rows n bo arr tx log builder msg fence first Tables Post(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp Tables Post Ptr Dom Byte(fun a _=>Below a)))Dom)). }
split.
{ apply(LiftG _ My).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
refine(proj1(Yh6X head cell dir floor packet stop start origin x y ev bs pl rows n bo arr tx log buf address msg fence first lo kb(fun _ _=>False)hp top Ev After Layout Packet Old Ptr Pt Al Span Dom Byte _ _ _ Mx FP FB(Qx x eq_refl eq_refl eq_refl))).
- intros name Hit;apply Keys;destruct Hit as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros b len Bad;contradiction.
- intros a Small _;exact(Below a Small). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YDK en x y bs tx msg fence first Word(conj _(Yxy x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y5e x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgRK x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Replay&Qx&Old&Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YLu z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgUQ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(YgUY input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgpT input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ refine(YzP en x y bs tx msg Replay _).
intros Rx.
exact(proj2(Yh6o x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved(proj1 Tz)Addr Safe Sponge Run Time(pinned_frame x x z bs tx msg eq_refl(conj Rx(fun _ _=>eq_refl))))). }
split.
{ pose proof(path_mapped _ _ _ _ Map Visit)as Mz.
apply(LiftG _(YQ _ _ _ _ Run Mz)).
destruct(Y7i origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Ev)as(ws&item&items&Placed&Gap&Seed&Prefix).
exact(Yh6t input ctxt initial k head cell dir floor packet stop sys z y v lower bs pl rows n bo arr tx log buf address msg fence first lo items key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time Sponge Before After Tz Addr Safe(proj1(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item items Placed Gap Seed Prefix))PL O BA LowFloor SP Nib OriginHead(Qx z eq_refl eq_refl eq_refl)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(Yguh input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YDK en x y bs tx msg fence first Word(YDK x z y bs tx msg fence first(YuW x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Replay&Qu&Old&Ready&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->YoB tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgpW en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
assert(Addr:exists key,Ya u(strlit "addr")key/\Ycv bs tx msg fence first u key).
{ destruct(YNd en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
pose proof(path_mapped _ _ _ _ M Seen)as Mu.
destruct(Commit u last rv key Seen Old Ready(Qu u eq_refl eq_refl eq_refl)A Read Run)as(Gl&Repl).
split;[exact(YzP en u last bs tx msg Replay Repl)|].
split.
{ exact(LiftG _(YQ _ _ _ _ Run Mu)Gl). }
split.
{ pose proof(Ym9 en u move(Yi guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Yla origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
exact(conj New(YDK en u last bs tx msg fence first Word Upper)).
Qed.
End Qbqr.
Module Qbqs.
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
Import QY Qp6 QbiQ Qwc QbiR Qbia Qbfe QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbib Qbis QIx Qb6 Qbff Qhe Qbiw Qbj4 Qbj7 Qab Qbj2 Qqz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yh6w input ctxt s0 k head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->reached QG.entry_call start(Yi guestFn_modify_state_commit)en ->G en ->Live en ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Yak bs tx ->
(YcL bs key \/Ycb en bs tx msg fence first key) ->Ya en(strlit "addr")key ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return rv),fin) ->G fin/\YqX en fin bs tx msg.
Proof.
intros D start G Live Map Site Ge Le PL Before After Output Array Floor Order Sep Ke Run.
pose proof(path_mapped _ _ _ _ Map Site)as Me.
refine((fun result=>conj(proj1(proj1 result))(proj2(proj2(proj2(proj2(proj2(proj1 result))))))) (commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)en fin key rv Me Ge Le Ke Run _ _)).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcL bs key \/Ycb x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right;exact(Yca en x bs tx msg fence first key ToJournal K0)]. }
pose proof(Yn _ _ _ _ _ _ Site Hit)as Here.
destruct(Ygs6 start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V Here Eval)as(Gy&Ly&Regions&Records).
destruct(YgrM start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto)Slot T K V Here Eval)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YLs x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
refine(YgsC input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Mx(Yn _ _ _ _ _ _ Site Hit)Gx Lx PL Before After ltac:(lia)Array ltac:(lia)Order Eval _ _).
+intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
+intros a b r tab q Visit _ Ga La Sl T K Ev.
exact(YgsQ start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Visit Ev).
Qed.
End Qbqs.
Module Qbqt.
Import Qcz QdD.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QEy Qjt Qbk4 Qbk6 QCd QOM QOi Qee Qb6 Qyq Qbqr Qbqs Qwc Q6P QaF QdX QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qao Qts QJ Qac Qah Qaa QN QdC SiteTracker QG Qaz Qbv.
Import Qbk5 Qqz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yh6x input ctxt s0 k head cell dir floor packet stop ev sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->YF origin ev ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqX en t bs tx msg.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Ev Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &limit& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(Yh6v head cell dir floor packet stop ev input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0
Ev Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB Ge _).
intros u last rv key Seen Su Ready Gu A Read Run.
destruct(Y7i origin block pl rows n bo arr tx j buf address msg fence first lo start ev kb Layout Packet Ev)as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior& (rn&State) &Fl) &_).
refine(Yh6w input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop msg fence first address key rv
D M(Yn _ _ _ _ _ _ Pro Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Run).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
Theorem Yh6y input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc boot pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC boot))YaH ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\YqX x z bs tx msg.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet L0 PL Out BA Low SP Nib OriginHead FP FB Gx.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(Yh6x input ctxt initial k head cell dir floor packet stop ev start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
(proj1(proj1(proj1(proj2(proj2 B)))))Packet L0 PL Out BA Low SP Nib OriginHead FP FB(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))as(Gz&E).
exact(conj Gz(YzP x y z bs tx msg(YyV x y bs tx msg eq_refl)E)).
Qed.
End Qbqt.
Module Qbqu.
Import QlU.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcI QoU Qbk5 Qbkb QbT7 QhH Qb83 QfM Q6P QgR Q8Y Qyq Qar QT Qan QaJ QaF Qwo QaD QoT QQ QaK Qai QJ Qaa QN QG QbqN QbqH Qbqp Qbqt Qwc Qty QdX QbT3 QbmE Qqz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yh6z cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YqX s t bs tx msg.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.
intros L0 PL Out BA Low SP Nib FP FB Gs.
destruct Read as(Loc&Marks&_).
destruct(YWJ start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:Qjt.Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }
refine(Yh6s s bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
B(Loc ev E)Order Fetch Call PL ltac:(lia)BA ltac:(lia)SP Nib(Ykk input ctxt s0 k sys driver head D Root Path)FP FB Gs _).
intros h site args x body ls rt v z Hit Eq A Here Gx Old En Run Bound.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
exact(Yh6y input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Root U P Before After(Qab.path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time
Init Journal Hit Eq A Here En Run Bound Old Good L0 PL Out BA Low SP Nib(Ykk input ctxt s0 k sys driver head D Root Path)FP FB Gx).
Qed.
Theorem Yh70 cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout
L0 PL Out BA Low SP Nib FP FB Gs.
exact(proj1(Yh6z cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)).
Qed.
End Qbqu.
Module Qbqv.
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
Import QN Qap Qb5 QoT QbK Qce.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaI Qb8V QhF QY QB4 QmA Qby Qb9 Qae QaA Qas QajJ Qlw.
Lemma Yh71 {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yby s msg ->YJ9 s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya5 s child rec ->Ybg s child msg ->YtP bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yj s msg 152=Word(Yx a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yj s msg 160=Word(Yx b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya8 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya8 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Yaa(memory s)msg 152=Yx a)by(change(theWord(Yj s msg 152)=Yx a);now rewrite WordA).
assert(B:Yaa(memory s)msg 160=Yx b)by(change(theWord(Yj s msg 160)=Yx b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(Y73 s hp a child RA Floor)(Y73 s hp b child RB Floor))))))).
Qed.
End Qbqv.
