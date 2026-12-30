From Candidate Require Import ProofBatch0068 ProofBatch0040 ProofBatch0012 ProofBatch0011 ProofBatch0002 ProofBatch0047 ProofBatch0028 ProofBatch0039 ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0024 ProofBatch0003 ProofBatch0069 ProofBatch0067 ProofBatch0074 ProofBatch0057 ProofBatch0070 ProofBatch0044 ProofBatch0051 ProofBatch0054 ProofBatch0006 ProofBatch0023 ProofBatch0076 ProofBatch0071 ProofBatch0060 ProofBatch0065 ProofBatch0059 ProofBatch0077 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0046 ProofBatch0035 ProofBatch0037 ProofBatch0025 ProofBatch0001 ProofBatch0034 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0055 ProofBatch0063 ProofBatch0078 ProofBatch0045 ProofBatch0072 ProofBatch0010 ProofBatch0005 ProofBatch0009 ProofBatch0056 ProofBatch0058 ProofBatch0026 ProofBatch0004 ProofBatch0008 ProofBatch0061.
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
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
Module Qb66.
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
Import Qayr QaR QC7 QaW Qa9 QaQ Qbq QaH Qez Qar Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qays Qayt Qayu QOE QgV Q1i Qayv QfJ.
Theorem Yeya {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Y7 u bs tx msg fence first owns ->Yyy u bs pl rows n bo arr tx log buf pivot dir floor packet bytes ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->
(forall cell,104<=w2n cell ->w2n cell+8<=floor ->memory z cell=memory u cell) /\ YnH u z tx.
Proof.
intros M Base Root Target Look Build Scan At Run Tables Cat Rx Capture Retained.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ys0));apply in_map_iff;exists(f,cmd);auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Yb6 20(YZ r)key/\Ybd u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(Yeay x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
}
assert(Keep:forall cell,((104<=w2n cell/\w2n cell+8<=floor) \/Yeb0 u tx cell) ->memory z cell=memory u cell).
{ intros cell Choice;refine(Yean start en b u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Names Look Build Here Run Tables _ Operand).
destruct Choice as[(Low&End)|Header];[exact(Yeax u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Low End)|exact(Yeb1 u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Header)]. }
split;[intros cell Low End;apply Keep;auto|split].
- unfold Yj;apply Keep;right;left;reflexivity.
- intros aw off0 off Occ;unfold Yj;apply Keep;right;right;exists aw,off;auto.
Qed.
End Qb66.
Module Qb67.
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
Import Qayr QaR QC7 QaW Qa9 QaQ Qbq QaH Qez Qar Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr Qayw QauU QgV QbP Qayu Qag Qib Qd8 QtL Qayy QaA QkS.
Import QeJ QZa Qb66 QawH QiA Qet SiteTracker Qew Qfw.
Definition Yeyb:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=Ywh Yeyb f||Ywh(map fst Ys0)f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>Ywh scan_readers f||account_scan_writer f)Ydk=true.
Proof. vm_compute;reflexivity. Qed.
End Qb67.
Module Qb68.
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
Import Qayr QaR QC7 QaW Qa9 QaQ Qbq QaH Qez Qar Qau0 QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qays Qayt Qayu QOE QgV Q1i Qayv QfJ QfG Qb3L QeJ QtL QauU QbP Qayw Qag Qib QiG Qn0 Qep.
Theorem Yeyc {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->registered_scan_tables u bs pl rows n bo arr tx log buf pivot dir floor packet bytes msg fence first owns ->YbA u msg ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->YbA z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Init Stable Rx Capture Retained.
pose proof(proj1 Init)as Tables.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ys0));apply in_map_iff;exists(f,cmd);auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Yb6 20(YZ r)key/\Ybd u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(Yeay x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
}
destruct Init as(_&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Tables as(h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More).
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
pose proof(YebB u tx hp old fresh _ parts records zones Tr G Sep Operand)as Addr.
destruct(Yeb2 start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(lia)Addr)as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Key:keeps_key(Yag false)YeEc cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)|lookup_merge_table_body Look(Yi guestFn_add_code_change)|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)];reflexivity. }
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(R:forall q,List.In q ws ->Ybd u hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeq6 u z msg hp top index ws Stable H ltac:(lia)(proj1 Grow)Name(Yar _ _ vector_index_closed(cmd,u)Code Key _ _ Run)Ready Warm R Dom Byte _ _ _).
- intros a C;exact(Keep msg 176 a(proj1 Heat)C).
- intros p k a Seg C;exact(Keep p k a(Safe p k Seg)C).
- intros r I p k a Seg C;exact(Keep p k a(Yeb7 u hp parts records zones msg Heat ws Warm R r I p k Seg)C).
Qed.
End Qb68.
Module Qb69.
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
Import Qb37 Qb36 Ql7 QfG.
Lemma YnT {F}(s t:state 64 F)msg:Yl t=Yl s ->YbA s msg ->YbA t msg.
Proof.
intros Frame S hp ix H N R b k Seg.
assert(To:forall h r,YaB t h r ->YaB s h r).
{ intros h r(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfL t s h h _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _);
[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))]. }
assert(B:Yo s hp)by(change(Yo(Yl s)hp);rewrite<-Frame;exact H).
assert(G:FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)))by(change(FLOOKUP(globals(Yl s))(Yag false)=Some(ValWord(Yx ix)));rewrite<-Frame;exact N).
destruct(S hp ix B G(To _ _ R)b k Seg)as(M&A);split;[exact M|].
intros warm r p len Bind I(L&W&Wide&Live)Piece.
apply(A warm r p len);[|exact I| |exact Piece].
- change(List.Forall2(YaR(Yl s)msg)message_access_rows warm);rewrite<-Frame;exact Bind.
- split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YlA t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _);
[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))].
Qed.
End Qb69.
Module QjH.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QiG.
Definition YdP {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64 ->(word 64->N->Prop)->(word 64->Prop)->YAx->Prop):=Y7 s bs tx msg fence first owns/\YT1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>(Ycx parts records zones packet bytes/\YAN s hp parts records zones msg) /\extra hp parts records zones).
Lemma Yeg {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&_) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 18(split;[assumption|]);exact IX.
Qed.
End QjH.
Module QWw.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR.
Theorem Yeyd {F}(s t:state 64 F)bs tx msg fence first hp stop owns:Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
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
End QWw.
Module QL8.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QjH.
Definition YwY {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):=YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>forall b len,Yen s hp dir parts records zones b len ->X b len:Prop).
Lemma Yeye {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop)hp:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yo s hp ->
(forall parts records zones,YcM s hp dir parts records zones ->forall b len,Yen s hp dir parts records zones b len ->X b len) ->YwY s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(T&h&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&Heat&IX)Ptr Cover.
unfold Yo in A,Ptr;rewrite Ptr in A;injection A as<-.
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat(Cover _ _ _ B))|exact IX].
Qed.
Theorem Yeyf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):mapped s ->YwY s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->Yjy s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->YwY t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X.
Proof.
intros M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)H Stop Al Span Cover IxCover G Dom Byte Keep.
destruct Heat0 as(Packet&Heat).
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzp s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yh8 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&n' &O&Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold Yh8;tauto. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcM t top dir parts records zones).
{ eapply(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a Word;exact(Keep b k a(DirCover b k Piece)Word). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YAN t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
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
- split;[exact(conj Packet HeatT)|].
intros b len Piece;apply DirCover;apply(YvX s t hp top dir parts parts records zones Dir);[|exact Piece].
intros b0 k Q a C;exact(Keep b0 k a(DirCover b0 k Q)C).
Qed.
End QL8.
Module Qb6A.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QaQ Q1i Qb3L QfG.
Theorem Yeyg {F}(s t:state 64 F)bs tx msg fence first owns X:Y7 s bs tx msg fence first owns ->Yjy s bs tx msg owns X ->
(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->YnH s t tx.
Proof.
intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&Block&Rows&Warm&Group&_)Cover Keep.
assert(Read:forall a,Yh8 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Rows Warm Group a C)as(b&n&O&W);exact(Keep b n a O W). }
split;[unfold Yj;apply Read;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybn s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yj s tx 16=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;auto).
pose proof(Ycw s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yj;apply Read;right;right;right;exists q,(Yx q),88;split;[exact Member|split;[exact Seg|]].
assert(off+8<=88)by(cbn in I;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yeyh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)X:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Yo s hp ->w2n hp<=w2n top ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->Yjy s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->YbA t msg.
Proof.
intros owns(Rt&h&parts&records&zones&old&fresh&index&Ph&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Rest)S H Grow Nt Dom Byte Cover Ix Keep.
destruct Rt as(h0&os&fs&ws&P0&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&More).
unfold Yo in H,Ph,P0;rewrite H in Ph,P0;injection Ph as<-;injection P0 as<-.
assert(Read:forall a,Yh8 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Br Trow Warm Gr a C)as(b&k&O&W);exact(Keep b k a O W). }
refine(Yeq6 s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a W;apply Read;right;right;left;exact W.
- intros b k a Seg W;apply(Keep b k a(Ix index Name Ready b k Seg)W).
- intros r I b k a Seg W;apply Read;right;right;right;exists r,b,k;exact(conj(in_or_app _ _ _(or_intror I))(conj Seg W)).
Qed.
End Qb6A.
Module Qb6B.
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
Import QA7 Qf6 Qbd.
Theorem Yeyi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in
List.In spec(block_rows++[YaF]) ->Yj s bs(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->mapped s ->Y7 s bs tx msg fence first owns ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YnH s t tx/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros base owns InSpec Field T K V M Tables Run.
pose proof(Yqh s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct(Ybn s bs _ _ spec Old InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Ykr s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(Yfk _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybn s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yj s tx 16=Word(Yx r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:Yx q<>Yx r).
{ intro E;rewrite Eq in Unique;repeat rewrite<-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fs++ws))(Yx q)Unique).
rewrite<-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YZ r(Yx r)88)by(left;auto).
destruct(Ycw s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yj;eapply(Ykr s t hp q key val rv Ready H Max M T K V Run(Yx r)88 _ Low Len Hi(proj1(Yfk _ _)Apart _ _ Seg)).
unfold YB;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb6B.
Module Qx2.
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
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb6B Q1i.
Definition YfA(owns:word 64->N->Prop)(lo:N)(bs arr buf a:word 64):=lo<=w2n a/\88<=w2n a/\(w2n a+8<=w2n bs \/w2n a+8<=w2n arr+128) /\
(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) /\exists b k,owns b k/\YB b k a.
Definition YmQ {F}(s t:state 64 F)tx(wanted:word 64->Prop):=YnH s t tx/\forall a,wanted a ->memory t a=memory s a.
Lemma YHf {F}(s t:state 64 F)tx wanted:Yl t=Yl s ->YmQ s t tx wanted.
Proof.
intros E;split;[split|];[exact(f_equal(fun z=>Yj z tx 16)E)|intros q _ off _;exact(f_equal(fun z=>Yj z q off)E)|intros a _;exact(f_equal(fun z=>memory z a)E)].
Qed.
Lemma Yvr {F}(s u t:state 64 F)tx wanted:YmQ s u tx wanted ->YmQ u t tx wanted ->YmQ s t tx wanted.
Proof.
intros((A&B) &W)((C&D) &V);split;[split|];[exact(eq_trans C A)|intros q Q off I;exact(eq_trans(D q(eq_trans A Q)off I)(B q Q off I))|intros a I;exact(eq_trans(V a I)(W a I))].
Qed.
End Qx2.
Module Qb6C.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qa7 QWw Qay3 Qfj QvJ Qag Qkm QHb Qxz Q7c QG.
Local Abbreviation Yg0:=(YhH true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydm Yg0=true/\keeps_key(strlit "ts")YAa Yg0=true.
Proof. split;reflexivity. Qed.
Theorem Yeyj {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yg0 s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YV b n buf 64) ->YEb s hp buf X ->Y7 s bs tx msg fence first region ->Yjy s bs tx msg region X ->evaluate(Yg0,s)=(Some(panSem.Return ret),t) ->YeO6 hp buf X t/\Y7 t bs tx msg fence first region/\Yb9 X s t.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run.
assert(Entry:YeO6 hp buf X s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Live)))).
destruct(YeOB initial Yg0 s hp buf X M Base Root Bounds Away Buf End Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Words).
split;[exact Final|split;[|exact Words]].
destruct Final as(top&P&A&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);pose proof(YP _ _(proj1 M)_ _ Root)as C.
refine(Yeyd s t bs tx msg fence first hp top region Tables H P A Grow(Yar _ _(proj1 Qfj.block_pointer_after_init)(Yg0,s)C(proj1 storage_alloc_globals)_ _ Run)
(Yar _ _(proj1 message_transaction_pointer)(Yg0,s)C(proj2 storage_alloc_globals)_ _ Run)D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b&n&O&W);exact(Words b n a O W).
Qed.
End Qb6C.
Module Qb6D.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qa7 QWw Qay3 Qfj QvJ Qag Qkm QHb Qxz Q7c QG.
Local Abbreviation Yg0:=(YhH true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydm Yg0=true/\keeps_key(strlit "ts")YAa Yg0=true.
Proof. split;reflexivity. Qed.
Import QbF QaA QHb ProtectedGlobal Qab QZ QL8 Qb6A QeJ Qx2 QfG Qb6C QiG Qjs.
Import panLang.
Example storage_allocation_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k YNw)(functions guestAst) &&keeps_key k YNw Yg0)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End Qb6D.
Module Qb6E.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
End Qb6E.
Module Qb6F.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qaxk QaY Qaxj QpA QQe Qas.
End Qb6F.
Module Qb6G.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qa7 QWw Qay3 Qfj QvJ Qag Qkm QHb Qxz Q7c QG.
Local Abbreviation Yg0:=(YhH true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydm Yg0=true/\keeps_key(strlit "ts")YAa Yg0=true.
Proof. split;reflexivity. Qed.
Import QbF QaA QHb ProtectedGlobal Qab QZ QL8 Qb6A QeJ Qx2 QfG Qb6C QiG Qjs.
Import panLang.
Import QaP Q6b QjO Qb6D QXC Qpr QQe QaJV QcQ QKb QYh Qkt Qb3 Qzn QsX Q4i QarO.
Theorem Yeyk {F}(s t:state 64 F)hp R out l idx frame ret:Y6A s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->w2n a+8<=w2n hp/\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->evaluate(Yi guestFn_lst_upsert_idx,s)=(Some(panSem.Return ret),t) ->Ye5g s t 40 frame ret.
Proof.
intros(Below&Data&Disj&Formed&Ro&H&Al&Limit)Rl M L I W Apart Run.
destruct(Formed l Rl)as(data&used&slots&Sl).
pose proof Sl as(Vec&Used&Slots&Width&Before&Header&Buffer).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(Lb&Lw&Lh);destruct(Below data(slots*40)Rd)as(Db&Dw&Dh).
apply(Ye29 s t l data hp used slots 40 frame idx ret M H Limit L W I);[|exact Run].
split;[exact Vec|split;[exact Used|split;[exact Slots|split;[lia|split;[lia|]]]]].
intros a Cell;destruct(Apart a Cell)as(Old&Diff);split;[exact Old|split;[exact(Diff data(slots*40)Rd)|]].
intros off In ->;pose proof(Diff l 24 Rl)as D;assert(off<=16)by(cbn in In;lia).
rewrite Yq in D by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb6G.
Module Qb6H.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qaxk QaY Qaxj QpA QQe Qas Qas9 Qas8 QaP Q4i Qax QjO QdR QbJ QuP QarO Q2M Qwa QaH.
Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
Local Definition tail_member f:=existsb(fun k=>bool_decide(k=f))tail_names.
End Qb6H.
Module Qb6I.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qaxk QaY Qaxj QpA QQe Qas Qas9 Qas8 QaP Q4i Qax QjO QdR QbJ QuP QarO Q2M Qwa QaH Qc1 QcG Qc4 Qdx Qeu QlG Qb6G Qb6H QXC Qoy QdW QaI QsX QawC.
Local Definition Yeyl(p:prog 64):=match p with|DecCall l One f[Const w]_=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24)
|_=>false end.
Local Example tail_floor_checks:YC0 after_ensure=true/\
forallb(YaG Yeyl QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qb6I.
Module Qb6J.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qb6E Qb6F Qb6I Qjs Qzn QdW QA6 QaP QpA Qas Qag.
Definition Yeym {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx):heap_assertion.
Proof.
set(read:=fun a=>exists b n,Yen s hp tab parts records zones b n/\YB b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
End Qb6J.
Module Qb6K.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi QQe Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n Qpr.
Open Scope N_scope.
Theorem Yeyn {F} X(s0 s t:state 64 F)rows heap R out rv:Ye7 X s0 s heap rows R out ->mapped s ->88<=w2n heap ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->evaluate(Yi guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data hp,w2n heap+24<=w2n data/\rv=ValWord heap/\w2n heap<=w2n hp/\Ye7 X s0 t hp rows(YeJP R heap data)out/\
YeJP R heap data heap 24/\(forall b len,R b len ->YeJP R heap data b len).
Proof.
intros(State&Below&Data&Disj&Formed&Ro&Hp&Al&Limit)M Floor Esz Cap Run.
destruct(YeNO X s0 s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)as(data&hp& -> &Ht&Bnd&State' &Below' &Data' &Rh&Head&Al').
destruct(Ye4s s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia)ltac:(lia)ltac:(change(80<18446744073709551616);lia)Run)as(data2&stop2&_&_&_&_&New).
destruct(Below out 96 Ro)as(_&_&O3).
pose proof(w2n_lt Yz)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[exact Head|];split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(YeJX R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> &_)|(_&Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3).
apply(YeJb s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(YdL2 s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite YeJT by hcw In;cbn in In;lia|exact Run].
Qed.
End Qb6K.
Module Qb6L.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi QQe Qip Qdk QaS Qp2 QtF.
Import Q8n Qpr Qaxd Qme Qb6K Qoy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem Yeyo {F} X(s0 s u:state 64 F)rows rec0 r heap R out key base len:let tab:=Yx r in
Ye7 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->YoU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcX(table_arrays_at r))(Qas.table_stride r)key 32 ->88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->(forall c k,YZ r c k ->YV base len c k) ->evaluate(YeK1,s)=(None,u) ->exists stop R1 r1,(forall a,YB base len a ->memory u a=memory s a) /\(forall b k,R1 b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop/\(forall b len,R b len ->R1 b len) /\Yx r1=tab/\Ye7 X s0 u stop(Y32 rows rec0 r1)R1 out/\
R1 heap 24/\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Low Width End Diff Run.
unfold YeK1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(Yrh _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(Ie:Ye7 X s0 en1 heap rows R out)by(apply(YpB X s0 s);[reflexivity|exact Inv]).
destruct(Yeyn X s0 en1 u4 rows heap R out val Ie Me(YeNK X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)as(data&hp&DataAbove& -> &Grow&Inv1&Rh&Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in*.
assert(Iw:Ye7 X s0 w hp rows(YeJP R heap data)out)by(apply(YpB X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Ynr by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Ynr by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply Yvi).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Ynr by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&_&_&_&_&C4&_).
assert(Mw:mapped w)by(split;[change(code u4=Yh);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(FirstKeep:forall a,YB base len a ->memory w a=memory s a).
{ intros a C;destruct(proj2 Ie)as(_&_&_&_&_&P&_&Hi).
exact(YdL2 en1 u4 heap _ a Me P Hi ltac:(unfold YB in C;lia)Body). }
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeK5 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Ye7 X s0 en2 hp rows(YeJP R heap data)out)by(apply(YpB X s0 w);[reflexivity|exact Iw]).
destruct(YeNW X s0 en2 z hp rows(YeJP R heap data)out rec0 r key heap v Ie2 H0(YeNC _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Grow2&Addr&Inv2).
exists stop,(YeJP R heap data),r1;split.
- intros a C;transitivity(memory w a);[|exact(FirstKeep a C)].
destruct(proj2 Ie2)as(_&_&_&_&_&P&_&Hi).
destruct(proj1(proj1(proj1 Ie2))rec0 r H0)as(_&_& (_&Ready&_) &_).
apply(Ykr en2 z hp r key heap v(proj1 Ready)P Hi Me2 eq_refl eq_refl eq_refl Body2 base len a Low Width ltac:(lia));[|exact C].
apply(proj1(Yfk(fun c k=>c=base/\k=len)r));[intros c k x n[-> ->]In;exact(Diff x n In)|auto].
- split;[intros b k[Old|[[->_]|[->_]]];auto;right;lia|].
split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
+apply(YpB X s0 z);[reflexivity|exact Inv2].
+exact Lw.
+exact Ow.
Qed.
End Qb6L.
Module Qb6M.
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
Import Q6a QcJ QfN Qa0 Q4L QaO Qac Qou QdP QsX Qaqj Qak QY Qlk QsU QaP Qf7 QQ Qad Qbm Qaa Qae QaG Qaw Q4i Qfc Qam QJ Qaf.
Import list.
Import QarO QdH Qaai QarP Qbc Qas8 QXC Qb6G Qpr.
Theorem Yeyp {F}(s t:state 64 F)hp R out l idx frame payload ret:Y6A s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall a,cells frame a ->w2n a+8<=w2n hp/\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->evaluate(storage_upsert,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Inv Part M L I Value Ty Apart Run a Own.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&slot&z&fin&Args&Look&Enter&Push&Post&Write&End&_).
change(extra.OPT_MMAP(eval s)[loc "l";Const(n2w 40);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,I in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yi guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Push with evaluate(_,?u)=_=>set(en:=u)in*end.
assert(Ie:Y6A en hp R out)by exact Inv.
destruct(Yeyk en z hp R out l idx frame slot Ie Part M eq_refl eq_refl eq_refl Apart Push)as(ptr& -> &Fit&Keeps).
destruct(Keeps a Own)as(Away&Prior).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory fin a).
transitivity(memory z a);[|exact Prior].
eapply(Ye5l _ fin ptr(strlit "new_value")payload ret(YaS _ _ _)_ Ty Fit Write a Away).
Unshelve. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qb6M.
Module Qb6N.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi QQe Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n Qpr Qaxd Qme Qb6L Qb6M Qaxj Qas8.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem Yeyq {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret base len a:let tab:=Yx r in
Ye7 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->YoU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcX(table_arrays_at r))(Qas.table_stride r)key 32 ->88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->YB base len a ->
(forall c k,YZ r c k ->YV base len c k) ->(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->evaluate(YUG,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I V Shp Rel Low Width End Cell Diff Apart Run.
assert(Old:w2n a+8<=w2n heap)by(unfold YB in Cell;lia).
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yh)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Ye7 X s0 en heap rows R out)by(apply(YpB X s0 s);[reflexivity|exact Inv]).
pose proof(Yx2 en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply Yvi).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Ynr by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Ye7 X s0 s2 heap rows R out)by(apply(YpB X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Ynr by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply Yvi).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nm Nl;unfold s2;rewrite Ynr by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaD YeK3 YeK4 _ _ _ eq_refl Run2)as(u3&Choice&Up).
unfold YeK3 in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.Q0j.loc]in Choice.
destruct(YK0 en z1 val Get)as[Missing|(st&v&_&_&Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3&_&_&_&_&_&C3&_).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(Yeyo X s0 s2 u3 rows rec0 r heap R out key base len I2 H0 M2 T2 K2 Rel Low Width End Diff Choice)as(stop1&R1&r1&Kept&Fresh&Grow1&Incl1&Addr1&I3&Rh&Lu3&Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
transitivity(memory u3 a).
+refine(Yeyp u3 u2 stop1 R1 out heap idx(YiE a(memory s a))nv ret(proj2 I3)Rh M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros x E;change(x=a)in E;subst x;split;[lia|intros b k B;destruct(Fresh b k B)as[P|P];[exact(Apart b k P)|left;lia]].
+rewrite(Kept a Cell);exact(f_equal(fun st=>memory st a)F2).
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Yrw en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YeJi en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YMX en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Ye7 X s0 s3 heap rows R out)by(apply(YpB X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply Yvi).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Ynr,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Ynr,Os2 by discriminate;exact V).
assert(Same:memory s3 a=memory s a)by exact(f_equal(fun st=>memory st a)F2).
transitivity(memory s3 a);[|exact Same].
refine(Yeyp s3 u2 heap R out x idx(YiE a(memory s a))nv ret(proj2 I3)Rx M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros y E;change(y=a)in E;subst y;exact(conj Old Apart).
Qed.
End Qb6N.
Module Qb6O.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qaxk QaY Qaxj QpA QQe Qas Qb6N.
Theorem Yeyr {F} X(s0 s t:state 64 F)hp rows R out ad r slot idx nv ret base len a:mapped s ->Ye7 X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Ycz slot 32 a ->exists b n,X b n/\YB b n a) ->88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->YB base len a ->
(forall c k,YZ r c k ->YV base len c k) ->
(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Inv Hr Ad Slot Index Value Shape Query Low Width Bound Cell Diff Apart Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv&last&Read&Rest& ->).
pose proof Inv as(((Rows&_) &_&Frozen) &_);destruct(Rows ad r Hr)as(Field&InDom&_).
cbn[ProofBatch0071.Q0j.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as<-.
set(u:=set_var(strlit "t")(Val(Word(Yx r)))s)in*.
assert(Iu:Ye7 X s0 u hp rows R out)by exact(YpB X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yx r))by(unfold u,Ya;apply Yvi).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Ynr by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Ynr by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Ynr by discriminate;exact Value).
pose proof(YeO4 X s0 u hp rows R out ad r slot Iu Hr Query)as Key.
exact(Yeyq X s0 u last rows ad r hp R out slot idx nv ret base len a Iu Hr M T K I V Shape Key Low Width Bound Cell Diff Apart Rest).
Qed.
End Qb6O.
Module Qb6P.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qb6E Qb6F Qb6I Qjs Qzn QdW QA6 QaP QpA Qas Qag Qb6J Qb6O.
End Qb6P.
Module Qb6Q.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import Qab QBD Qasv Qasw QG Qb3 Qaq Qoh Qzn Qdh QatG Qata QzZ Qol Qhz Qatl.
Theorem Yeys {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y5r s ->Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yz ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ynv s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) ->
(forall caller key,reached Y5r s YXM caller ->Ya caller(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) ->evaluate(Y5r,s)=(Some(panSem.Return rv),t) ->rv=ValWord ad/\exists end_fields hp fresh,Yo t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yz/\
Ynv t hp accounts 20 24(Ypn segments ad end_fields) (fun _ p=>Y9h records ad p) /\account_list_catalog t hp(Ypn segments ad end_fields)(Y9h records ad)(YeBJ zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yj t ad 16=Word l/\forall k b len,fresh k b len ->w2n l<=w2n b) /\Y63 s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye5Q s t ad tab1 rv Ms H Low High Al A Old Run)as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&At&Publish&Exit&Mc&AdC&Hc&S1&S2&L1&D1&L2&D2&L3&D3&Before&New).
destruct(Ye5T caller fin rv(proj1 Mc)Publish)as(tab&key&Table&Key).
destruct accounts_key_preserved as(Entries&Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yal _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as<-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Ye5X s caller ad stop accounts 20 24 3 segments(fun _ p=>records p)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Ye6C caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as(Lists&Range&Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(YeAr s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S)_).
intros b len x Own Cell;apply Before;unfold YB in Cell;specialize(Bounds b len Own);lia. }
pose proof(YeBK caller ad stop segments records zones _ OldLists(fun b len Own=>proj2(proj2(Bounds b len Own)))ltac:(lia)Lists Range Apart)as Added.
assert(Wider:Ynv caller stop accounts 20 24(Ypn segments ad stop)(fun _ p=>Y9h records ad p)).
{ destruct Index as[E|(Layout&Values)];[left;exact E|right;split;[exact Layout|]].
refine(Ybme caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit&Covered).
assert(Space:forall b len,Ypn segments ad stop b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(YeA7 caller fin ad stop accounts key rv(fun _ p=>Y9h records ad p) (Ypn segments ad stop)Mc Hc(YeA9 start caller stop M Base(Yn _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key Wider ltac:(intros;left;reflexivity)Space
ltac:(intros a W;destruct(Covered a W)as(b&len&B&Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)as(Result&hp&Ptr&Align&Room&Next&Values&Resident&Kept).
assert(Final:Y63 caller t(Ypn segments ad stop)).
{ intros b len x Own Cell;change(memory(Yl t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(Ye6A l1 l2 l3 d1 d2 d3);split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(Ynv(Yl t)hp accounts 20 24(Ypn segments ad stop)(fun _ p=>Y9h records ad p));rewrite Exit;exact Next|split].
- eapply YeAr;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. split.
+exists l1;split.
*unfold Yj;rewrite(Final ad(w2n stop-w2n ad)_(or_intror(conj eq_refl eq_refl)))by(unfold YB;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia).
destruct(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))as(_&_&Bal&_);exact(proj1(proj2(proj1 Bal))).
*intros[]b len[[->_]|[->_]];lia.
+intros b len a OldSeg Cell;rewrite(Final b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YB in Cell;lia.
Qed.
End Qb6Q.
Module Qb6R.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QBD Qasv QzZ Qasw QG Qb3 Qaq Qab Qasx Qasy Qhz.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ynv s hp tab size stride segments owns ->Ynv t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qat8 Qoh Qzn Qdh Qata QatG Qatl Qb6Q Qatm.
Theorem Yeyt {F}(start s t:state 64 F)ad accounts key rv segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YLQ s ->Yo s ad ->sourceBase<=w2n ad<=w2n Yz ->96<=w2n ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->Ynv s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) ->
(forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->evaluate(YLQ,s)=(Some(panSem.Return rv),t) ->rv=ValWord ad/\exists end_fields hp fresh,Yo t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yz/\
Ynv t hp accounts 20 24(Ypn segments ad end_fields) (fun _ p=>Y9h records ad p) /\account_list_catalog t hp(Ypn segments ad end_fields)(Y9h records ad)(YeBJ zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yj t ad 16=Word l/\forall k b len,fresh k b len ->w2n l<=w2n b) /\Y63 s t segments.
Proof.
intros M B Enter H(Low&High)Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeAA s t ad accounts key rv Ms H Low High Tab Key Run)as(entry&fin&tab1&At&Fill&Exit&Me&He& (Lo&Hi) &Al&Ad&Old&G&Ke&Mem&Dom&Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply YeAr;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(Yeys start entry fin ad tab1 accounts rv segments records zones M B(Yn _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base(builder_index_transport s entry ad accounts 20 24 segments(fun _ p=>records p)Mem Dom Endian In)EntryCatalog Bounds
ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(YeAH F entry caller(proj1 Me)Here),Ke in K;injection K as<-;exact(conj Fit Query))Fill)as(Result&end_fields&hp&fresh&Ptr&Align&Size&Room&Next&Lists&NewRange& (l&Offset&FloorList) &Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(Ynv(Yl t)hp accounts 20 24(Ypn segments ad end_fields)(fun _ p=>Y9h records ad p));rewrite Exit;exact Next|split].
- eapply YeAr;[exact Lists|lia| |auto|].
+intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+intros b len x S C;change(memory(Yl t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. split.
+exists l;split;[change(Yj(Yl t)ad 16=Word l);rewrite Exit;exact Offset|exact FloorList].
+intros b len a OldSeg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qb6R.
Module Qb6S.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QBD Qasv QzZ Qasw QG Qb3 Qaq Qab Qasx Qasy Qat7 Qat9 Qoh QatA QatB Qh0 Qdh Qata QatG Qatm Qhz Qb6R Qatn.
Definition Yeyu {F}(s:state 64 F)ptr records zones(rs:word 64->Prop)(zs:YAx):=
(forall p,rs p ->records p \/p=ptr) /\forall b len,YKK rs zs b len ->YKK records zones b len \/exists l,Yj s ptr 16=Word l/\w2n l<=w2n b.
Theorem Yeyv {F}(start s t:state 64 F)hp accounts key ptr segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_bal_ensure_account)s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->96<=w2n hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->Ynv s hp accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->evaluate(Yi guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists next more records' zones',Yo t next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n next) /\
Ynv t next accounts 20 24 more(fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr/\Ypc hp segments records zones more records' zones' /\Yeyu t ptr records zones records' zones' /\Y63 s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeAd s hp accounts 20 24 segments(fun _ p=>records p)In)as(Layout&Values).
pose proof(YeAe s hp accounts 20 24 Ms Layout)as Base.
pose proof(YeAZ s accounts hp Ms Layout)as Low.
destruct(YeAc s t accounts key ptr records Ms Table Key Values Run)as[(Member&Fr)|(entry&fin&At&Tail&Pre&K&Exit)].
- exists hp,segments,records,zones;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Ynv(Yl t)hp accounts 20 24 segments(fun _ p=>records p));rewrite Fr;exact In|split].
+eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+split;[exact Member|split;[apply Y26|]]. split;[split;intros;left;assumption|]. intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Ynv entry hp accounts 20 24 segments(fun _ p=>records p))by(change(Ynv(Yl entry)hp accounts 20 24 segments(fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(Yeyt start entry fin hp accounts key(ValWord ptr)segments records zones M B(Yn _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Ce Bounds Query Fit Tail)as(Result&end_fields&next&fresh&Ptr&Align&Size&Room&Next&Rows&NewRange& (l&Slot&ListBase) &Kept).
injection Result as Eq;subst ptr.
exists next,(Ypn segments hp end_fields),(Y9h records hp),(YeBJ zones hp fresh);split;[change(Yo(Yl t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+split;[change(Ynv(Yl t)next accounts 20 24(Ypn segments hp end_fields)(fun _ p=>Y9h records hp p));rewrite Exit;exact Next|split].
*eapply catalog_same_frame;[exact Exit|intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
*split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p[->|R];[right;lia|left;exact R]|apply YeBO;exact NewRange]]|]]. split.
-- split;[intros p[->|Old];tauto|].
intros b len(p&kind&A&Z);unfold YeBJ in Z;destruct(decide(p=hp))as[->|N].
++right;exists l;split;[change(Yj(Yl t)hp 16=Word l);rewrite Exit;exact Slot|exact(ListBase kind b len Z)].
++left;exists p,kind;destruct A as[Eq|Old];[congruence|auto].
-- intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qb6S.
Module Qb6T.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QBD Qasv QzZ Qasw QG Qb3 Qaq Qab Qasx Qasy Qat7 Qat9 Qoh QatA QatB Qh0 Qdh Qata QatG Qatm Qatn Qhz Qb6S.
Theorem Yeyw {F}(start s t:state 64 F)hp tab segments records zones key ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_bal_ensure_account)s ->YcM s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->
(forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->evaluate(Yi guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists stop more rs zs,aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\rs ptr/\
(forall b len,segments b len ->more b len) /\Y63 s t segments/\Ypc hp segments records zones more rs zs/\Yeyu t ptr records zones rs zs/\YcM t stop tab more rs zs.
Proof.
intros M Base Enter(H&Name&Floor&Bounds&Index&Lists)Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeAd s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&_).
pose proof(YeAZ s tab hp Ms Layout)as Low.
destruct(Yeyv start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia)Name Key Index Lists Bounds Query Fit Run)as(stop&more&rs&zs&Ptr&Align&Grow&Ext&Sized&Next&Post&Member&Progress&Private&Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|split;[exact Private|]]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(Yar _ _(proj1 accounts_key_preserved)(Yi guestFn_bal_ensure_account,s)(proj1 Ms)eq_refl _ _ Run);exact Name.
Qed.
End Qb6T.
Module Qb6U.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qas QY Qb6T Qb6S.
End Qb6U.
Module Qb6V.
Import Base Classical.
Import words.
Import panSem.
Import Qdh Qhz Qoh Qzn QdW Qaq QY.
Open Scope N_scope.
Definition Yeyx {F}(s:state 64 F)(records:word 64->Prop)(b:word 64)len:=
(records b/\len=40) \/exists ad kind,records ad/\Yj s ad(Yv8 kind)=Word b/\len=24.
Theorem Yeyy {F}(t:state 64 F)hp top tab parts records zones more rs zs(c:word 64)k:Ypc hp parts records zones more rs zs ->YcM t top tab more rs zs ->w2n c+k<=w2n hp ->(forall ad,records ad ->YV ad 40 c k) ->
(forall b len,YKK records zones b len ->YV b len c k) ->forall b len,Yeyx t rs b len ->YV b len c k.
Proof.
intros(_&GrowRecords&GrowZones) (_&_&_&_&_&Lists)Below Recs Zones b len[(R& ->)|(ad&kind&R&Slot& ->)].
- destruct(GrowRecords b R)as[Old|New];[exact(Recs b Old)|right;lia].
- destruct(YeBk t top more rs zs ad kind b Lists R Slot)as(base&n&Region&Start&End).
destruct(GrowZones base n(ex_intro _ ad(ex_intro _ kind(conj R Region))))as[Old|Fresh];[|right;lia].
destruct(Zones base n Old);[left|right];lia.
Qed.
End Qb6V.
Module QC8.
Import Base Classical.
Import words.
Import panSem.
Import QBN QwL QaH Qdi QfU Qfp Qaq Qiv Qae Qad QU QcC Qgh QdO QY.
Open Scope N_scope.
Theorem YJm {F}(s:state 64 F)hp tab P vals parts b n c k:Y0T s hp tab P vals ->YTz s hp tab 20 24 parts b n ->P c k ->YV b n c k.
Proof.
intros Ac(ks&ns&ord&pos&cap&Layout&Limit&Min&Count&_&Piece)Owned.
assert(Use:forall keys nodes order p capacity,YdI s tab keys nodes order p 20 24 capacity ->Yj s tab 80=Word(n2w capacity) ->w2n order+(capacity+1)*8<=w2n hp ->YvO P tab 24 keys nodes order capacity ->YV b n c k).
{ intros keys nodes order p capacity Other Read Bound Sep.
destruct Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Other as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite Keys in Keys';injection Keys' as<-;rewrite Nodes in Nodes';injection Nodes' as<-;rewrite Order in Order';injection Order' as<-.
rewrite Count in Read;injection Read as Eq;rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);lia);subst capacity.
destruct(Sep c k Owned)as(T&K&N' &O).
destruct Piece as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold YV in*;tauto. }
destruct Ac as[(keys&nodes&order&half&Ly&Head&_&_&_&_&_&End&Sep)|
((keys&nodes&order&half&p&next&Sep& ((Ly&Head) &_) &_&_&_&_&_&_&End) &_)].
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
Qed.
Import QrI Qas Qzn QdW.
Theorem Yeyz {F}(s:state 64 F)hp tab registry R X parts records zones rec r:Yjp s hp tab registry R X ->registry rec r ->
(forall b len,(records b/\len=40 \/exists ad kind,records ad/\Yj s ad(Yv8 kind)=Word b/\len=24) ->
(forall c k,YZ r c k ->YV b len c k) /\(forall c k,R c k ->YV b len c k)) ->forall b len,Yen s hp tab parts records zones b len ->
(forall c k,YZ r c k ->YV b len c k) /\(forall c k,R c k ->YV b len c k).
Proof.
intros(_&_&Accounts)Row Other b len[Table|Memory];[|exact(Other b len Memory)].
split;intros c k Owned;apply(YJm s hp tab(Yu6 registry R X)(YF2 registry)parts b len c k Accounts Table).
- right;right;exists rec,r;exact(conj Row(or_introl Owned)).
- left;exact Owned.
Qed.
End QC8.
Module Qyc.
Import Base Classical.
Import words.
Import panSem.
Import Qdh Qhz Qoh Qzn QdW Qaq QY Qb6S Qb6V Qas Qpr QC8 QrI QQe Qcp QeQ Qkt.
Open Scope N_scope.
Definition Yk7(registry:word 64->table_instance->Prop) (R:word 64->N->Prop)records zones:=forall c k,R c k \/(exists p r,registry p r/\YZ r c k) ->
(forall ad,records ad ->YV ad 40 c k) /\forall b len,YKK records zones b len ->YV b len c k.
Theorem Yez0 {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr r:Ye7 X origin s hp rows R out ->YcM s hp tab parts records zones ->Yjp u h tab nextrows R X ->nextrows ptr r ->YcM u h tab more rs zs ->
(rows ptr r \/exists l,ptr=hp/\Yj u ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->Ypc hp parts records zones more rs zs ->Yeyu u ptr records zones rs zs ->Yk7 rows R records zones ->forall b len,Yen u h tab more rs zs b len ->
(forall c k,YZ r c k ->YV b len c k) /\(forall c k,R c k ->YV b len c k).
Proof.
intros Group Cat Accounts Row Current Origin Grow(Created&NewZones)Apart.
refine(Yeyz u h tab nextrows R X more rs zs ptr r Accounts Row _).
intros b len Private.
assert(Old:forall c k,w2n c+k<=w2n hp ->(R c k \/exists p q,rows p q/\YZ q c k) ->YV b len c k).
{ intros c k End Member;destruct(Apart c k Member)as(Rec&Zones).
exact(Yeyy u hp h tab parts records zones more rs zs c k Grow Current End Rec Zones b len Private). }
split.
- intros c k Seg;destruct Origin as[Existing|(l& -> &Offset&Extent)].
+apply Old;[|right;exists ptr,r;auto].
destruct(proj1(proj1(proj1 Group))ptr r Existing)as(_&_& (_&Ready&_) &_).
exact(proj2(proj2(YB0 s hp r c k Ready Seg))).
+destruct(Extent c k Seg)as(Low&High);destruct Cat as(_&_&_&Bounds&_&Catalog).
destruct Catalog as[Lists Recs Coverage RecordApart ListApart Limit].
destruct Private as[(Member& ->)|(ad&kind&Member&Slot& ->)].
*destruct(Created b Member)as[Was| ->];[|left;exact Low].
destruct(Recs b Was)as(v&n&O&Start&End);specialize(Bounds v n O);left;lia.
*destruct(YeBk u h more rs zs ad kind b(proj2(proj2(proj2(proj2(proj2 Current)))))Member Slot)as(v&n&Zone&Start&End).
destruct(NewZones v n(ex_intro _ ad(ex_intro _ kind(conj Member Zone))))as[(q&j&Src&Z)|(l' &Observed&Floor)].
-- specialize(Limit q j v n Src Z);left;lia.
-- rewrite Offset in Observed;injection Observed as<-;right;lia.
- intros c k L;apply Old;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|left;exact L].
Qed.
End Qyc.
Module Qb6W.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qb6E Qb6F Qb6I Qjs Qzn QdW QA6 QaP QpA Qas Qag Qb6J Qb6O Qb6U Qyc.
End Qb6W.
Module Qb6X.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QiG.
Import QjH.
Theorem Yez1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top(X:word 64->N->Prop)extra(post:word 64->(word 64->N->Prop)->(word 64->Prop)->YAx->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->Yjy s bs tx msg owns X ->
(forall parts records zones old fresh,extra hp parts records zones ->YcM s hp dir parts records zones ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->Yc1 s hp(Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yud parts records zones r) ->exists more rs zs,Ypc hp parts records zones more rs zs/\YcM t top dir more rs zs/\post top more rs zs) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns post.
Proof.
intros owns M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &Evidence) &IX)H Stop Al Span Cover DirCover IxCover G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzp s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yh8 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&n' &O&Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold Yh8;tauto. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
destruct(DirCover parts records zones old fresh Evidence Dir B T Group Sep)as(more&rs&zs&Step&Dt&Post).
assert(Protect:forall b k,Ycx parts records zones b k ->Ycx more rs zs b k).
{ intros b k O;pose proof O as((q&m&Q&A&E) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q m Q).
apply(YXC hp _ _ _ _ _ _ _ _ O ltac:(lia)Step). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YAN t top more rs zs msg).
{ split;[exact(Protect _ _(proj1 Heat))|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|intros b k S;apply Protect;exact(Yeb7 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I b k S)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YlA s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,more,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkI;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I b k S;apply Protect;exact(Sep r I b k S).
- rewrite G by(cbn;tauto);exact Name.
- intros b k S;apply Protect;exact(Safe b k S).
- exact(YeBl hp dir _ _ _ _ _ _ floor Floor Bound Step).
- destruct Regions as(Bs&TxR&Ce&Bu&Ky);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- exact(conj(conj(Protect _ _ Packet)HeatT)Post).
Qed.
End Qb6X.
Module Qb6Y.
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
Import Qaxg Qaxf Q0j QUA QbQ QYs QaDh QWf QSu QaP Qae Qad QU QJ Qaf QaQ QQe Qaa Qac QQ QN QT QZ QY.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem Yez2 {F}(s t:state 64 F)ad tab1 ret:mapped s ->Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yz ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n tab1 ->evaluate(Y5r,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,YAF caller ad tab1 l1(Build_record_table 0 32 32 4) /\YeNa caller/\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached Y5r s YXM caller/\evaluate(YXM,caller)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yo caller stop/\w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n l1/\
w2n l1+24<=w2n d1/\w2n d1+160<=w2n l2/\w2n l2+24<=w2n d2/\w2n d2+64<=w2n l3/\w2n l3+24<=w2n d3/\w2n d3+48<=w2n stop<=w2n Yz/\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->Ye5P caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(YeNd s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem&KA1).
destruct(YeNe u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2&KA2).
destruct(YeNh v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)as(caller&fin&l2&l3&d1&d2&d3&stop&HA&KA3&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YAF v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(Ye5O u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YAF v ad tab l1(Build_record_table off 32 32 4) ->YAF caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(Ye5O v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split.
{ apply(Ye5O v caller ad tab1 l1 l1 0[16;24;32]Mv Mc T1v);try lia;try solve[cbn;intuition lia];exact Keep3. }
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
End Qb6Y.
Module QOG.
Import Base Classical.
Import words.
Import panSem.
Import QBN QwL QaH Qdi QfU Qfp Qaq Qiv Qae Qad QU QcC Qgh QdO QY.
Open Scope N_scope.
Import QC8 QpA Qdh QzZ Qatk.
Lemma YV5 {F}(s:state 64 F)hp dir P vals ks ns ord half b n:accounts_at s hp dir P vals ks ns ord half ->YtA dir ks ns ord(2*half)24 b n ->YTz s hp dir 20 24 P b n.
Proof.
intros[(Ly&Head&_&Min&_&_&_&End&Sep)|
(pos&next&Sep& ((Ly&Head) &_) &_&_&Min&_&_&_&End&_)]Piece.
- exists ks,ns,ord,(n2w 0),(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
- exists ks,ns,ord,pos,(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
Qed.
Lemma Yez3 {F}(s:state 64 F)hp dir P vals ks ns ord half parts records zones b n ad k p len:accounts_at s hp dir P vals ks ns ord half ->YtA dir ks ns ord(2*half)24 b n ->YcM s hp dir parts records zones ->records ad ->zones ad k p len ->YV b n p len.
Proof.
intros AT Seg(_&_&_&_&Index&Lists)Rec Zone.
destruct(catalog_coverage _ _ _ _ _ Lists ad k p len Rec Zone)as(q&span&Protected&Start&End).
pose proof(YV5 s hp dir P vals ks ns ord half b n AT Seg)as Piece.
pose proof(YJm s hp dir parts(Ye5U s parts(fun _ x=>records x))P b n q span Index Piece Protected)as[Before|After];unfold YV;lia.
Qed.
End QOG.
Module Qb6Z.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import QBN QpA QOG QC8 Qaq Qfp QaH QiN QzZ Qdh Qb3 QT Qae QU QY QQ Qad.
Open Scope N_scope.
Lemma Yez4 {F}(s:state 64 F)hp tab P Q v w:sourceBase<=w2n tab ->Y0T s hp tab P v ->Y0T s hp tab Q w ->Y0T s hp tab(fun b len=>P b len \/Q b len)v.
Proof.
intros Low A B;destruct(YJ6 _ _ _ _ _ A)as(ks&ns&ord&half&AT).
apply(Y2G _ _ _ _ _ ks ns ord half).
assert(Sep:YvO(fun b len=>P b len \/Q b len)tab 24 ks ns ord(2*half)).
{ apply Y8G;intros b n[Own|Own]c k Seg.
- exact(proj2(proj2(proj2(YeNr s hp tab P v ks ns ord half Low AT c k Seg)))b n Own).
- exact(YJm s hp tab Q w P c k b n B(YV5 s hp tab P v ks ns ord half c k AT Seg)Own). }
destruct AT as[(Ly&Hd&Em&Mn&Ak&An&Ao&End&_)|
(pos&next&_&Ready&Nx&Twice&Mn&Ak&An&Ao&End&Rows)].
- left;exact(conj Ly(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- right;exists pos,next;exact(conj Sep(conj Ready(conj Nx(conj Twice(conj Mn(conj Ak(conj An(conj Ao(conj End Rows))))))))).
Qed.
Definition Yez5 {F}(s:state 64 F)(hp tab key:word 64):=exists(Q:word 64->N->Prop)vals,Y0T s hp tab Q vals/\
(forall b len,Q b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
forall a,Ycz key 20 a ->exists b len,Q b len/\YB b len a.
Lemma Yez6 {F}(s t:state 64 F)hp top tab key:Yez5 s hp tab key ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yez5 t top tab key.
Proof.
intros(Q&vals&A&Fits&Cover)Grow Dom Byte Keep.
exists Q,vals;split;[exact(YeNY s t hp top tab Q Q vals vals A Grow Dom Byte(fun b len O=>or_introl O)(fun v O=>O)Keep)|].
split;[intros b len O;specialize(Fits b len O);lia|exact Cover].
Qed.
Lemma Yez7 {F}(s:state 64 F)hp tab parts records zones key:YcM s hp tab parts records zones ->
(forall a,Ycz key 20 a ->exists b len,parts b len/\YB b len a) ->Yez5 s hp tab key.
Proof.
intros(_&_&_&Fits&Index&Lists)Cover.
exists parts,(Ye5U s parts(fun _ ad=>records ad));exact(conj Index(conj Fits Cover)).
Qed.
Theorem Yez8 {F}(s t:state 64 F)heap acc owns vals key ad ret:Y0T s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->Yez5 s heap acc key ->w2n key+20<=dimword 64 ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->sourceBase<=w2n acc ->mapped s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->Ya s(strlit "value")ad ->vals ad ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yo t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yz/\Y0T t stop acc owns vals/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros State Bounds(Q&vs&Other&QB&Qry)Fit Hp Al Limit Base M T K V Own Run.
destruct(YeNZ s t heap acc(fun b len=>owns b len \/Q b len)vals key ad ret(Yez4 s heap acc owns Q vals vs Base State Other)ltac:(intros b len[I|I];[apply Bounds|apply QB];exact I)ltac:(intros a W;destruct(Qry a W)as(b&n&I&C);exists b,n;exact(conj(or_intror I)C))Fit Hp Al Limit Base M T K V Own Run)as(top&H&A&Span&Both&Keep).
exists top;refine(conj H(conj A(conj Span(conj _(fun b n a I=>Keep b n a(or_introl I)))))).
exact(YeNY t t top top acc _ owns vals vals Both(N.le_refl _)eq_refl eq_refl(fun b n I=>or_introl(or_introl I))(fun v I=>I)(fun a _=>eq_refl)).
Qed.
End Qb6Z.
Module Qb6a.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb6Y QrI Qb6Z.
Theorem Yez9 {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Ye7 X s0 s heap rows R out ->Yjp s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->Yez5 s heap acc key ->w2n key+20<=dimword 64 ->evaluate(YLQ,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows', (exists r l,ptr=heap/\ rows' ptr r/\(forall p q,rows' p q ->rows p q \/(p=ptr/\q=r)) /\Yj t ptr 16=Word l/\
forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YF2 rows' ptr/\
Ye7 X s0 t heap' rows' R out/\Yjp t heap' acc rows' R X.
Proof.
intros Inv(Acc&Base&AS)M K Q Fit Run.
pose proof Inv as(G&Reg);pose proof Reg as(Below&Data&Disj&Formed&Ro&Hp&Al&Limit).
pose proof(YeNm s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1&_&O3).
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&CallA&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_=>destruct(YdU en z(n2w 40)val(proj1 M)eq_refl CallA)as(p&Ptr&Grow&Lim2& -> &Mem&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yo in Hp';rewrite Hp' in Ptr;injection Ptr as<-.
set(tab1:=Yab heap(n2w 40))in*.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YQ _ _ _ _ CallA M).
assert(He:Yo entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite Ynr by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ&_&BeZ&_).
destruct(Yez2 entry u heap tab1 _ Me He ltac:(unfold sourceBase in*;lia)Lim2 ltac:(apply aligned_align)(YaS _ _ _)Grow Tail)as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&Extent&HA&KA&At&Pub&FrU&Mc&AdC&Hc&Bd1&Bd2&Bd3&Bd4&Bd5&Bd6&Bd7& (Bd8&Bd9) &Before&Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries&Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yal _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YeNG X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1&_&Lfirst&_).
destruct T1 as((Dom0&Cell0) &T88&Empty1).
destruct(YeND caller l1 tab1 R Yz8 ltac:(unfold sourceBase in*;lia) (proj2(proj2 Extent))ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks&ns&ord&half&St&Segs).
assert(Upper:forall c k,YZ(fresh_row tab1 ks ns ord half)c k ->w2n c+k<=w2n l1).
{ intros c k S;exact(proj2(proj2(YB0 caller l1 _ c k(proj1(proj2 St))S))). }
assert(StHigh:YeJg caller stop(fresh_row tab1 ks ns ord half)R).
{ destruct St as(Width&Ready&Apart&Own);exact(conj Width(conj(YqT caller l1 stop _ Ready ltac:(lia))(conj Apart Own))). }
set(rn:=fresh_row tab1 ks ns ord half)in*.
assert(Cell:memory caller heap=Word(Yx rn)).
{ unfold Yj in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(YeNj X s0 caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)Cell DomH StHigh ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap/\q=rn))in*.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y6A caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YB in Ca;lia. }
assert(InvC:Ye7 X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:Y0T caller stop acc(Yu6 rows' R X)(YF2 rows')).
{ apply(YeNY s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r&H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec&r& [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold YXM in Pub.
destruct(YaD(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YeK5 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
destruct(Yez8 en2 z2 stop acc(Yu6 rows' R X)(YF2 rows')key heap v2 ASc(YeNl X s0 caller stop rows' R out InvC)
(Yez6 s caller heap stop acc key Q ltac:(lia)DomC BeC MemKeep)Fit Hc AlC Bd9 ltac:(lia)Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2&Ht2&At2&Bound2&AS2&Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2&_&Be2&_).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as<-.
pose proof(Yar(strlit "bal_accounts")Yhr Entries(Yi guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yl(set_locals(locals caller)z2)=Yl z2)by reflexivity.
assert(FinalFrame:Yl u=Yl z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
exists stop2,rows';split.
{ exists rn,l1;split;[reflexivity|split;[right;split;reflexivity|split;[intros p q D;exact D|split]]].
- change(memory u(heap+n2w 16)%w=Word l1);rewrite(f_equal(fun st=>memory st(heap+n2w 16)%w)FinalFrame:memory u _=memory z2 _).
rewrite(Keep2 heap 24 _);[exact(proj1(proj2(proj1 Lfirst)))|right;right;exists heap,rn;split;[right;auto|right;auto]|].
unfold YB;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia.
- intros c k In;pose proof(Segs c k In);split;[change(w2n tab1<=w2n c)in H;lia|exact(Upper c k In)]. }
split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:Yl u=Yl z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(YpB X s0 z2);[transitivity(Yl u);[reflexivity|exact Fin]|].
split;[exact(YeNk X s0 caller z2 stop stop2 rows' R G2 ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:Yjp z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with|-Yjp ?T _ _ _ _ _=>change(Yjp(Yl T)stop2 acc rows' R X);replace(Yl T)with(Yl z2)by(rewrite<-Fin;reflexivity)end.
exact AI.
Qed.
End Qb6a.
Module Qb6b.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb6Y QrI Qb6a Qb6Z.
Theorem YezA {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Ye7 X s0 s heap rows R out ->Yjp s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->Yez5 s heap acc key ->w2n key+20<=dimword 64 ->evaluate(Yi guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ q c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r/\ (rows ptr r \/ (exists l,ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l))) /\
Ye7 X s0 t heap' rows' R out/\Yjp t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc&Base&AS).
rewrite ensure_body_exact in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yh)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YeNp s heap acc rows R X AS)as Outer.
pose proof(Yx2 en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Ye7 X s0 s1 heap rows R out)by exact(YpB X s0 s s1 heap rows R out F1 Inv).
assert(A1:Yjp s1 heap acc rows R X)by(change(Yjp(Yl s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply Yvi).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite Ynr by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YK0 en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(YeNo _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YMX en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YeKA _ _ _ _ Gd)as Fu.
exists heap,rows;split;[intros;left;assumption|];split;[lia|split;[intros rec r H;exact H|split;[destruct Own as(r&H);exists r;exact(conj H(or_introl H))|split]]].
+apply(YpB X s0 s1);[exact Fu|exact I1].
+lazymatch goal with|-Yjp ?T _ _ _ _ _=>change(Yjp(Yl T)heap acc rows R X);replace(Yl T)with(Yl s1)by(rewrite<-Fu;reflexivity)end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YK0 en z1 val Get)as[Missing|(st&v&_&_&Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeK9 _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
assert(Q1:Yez5 s1 heap acc key)by(change(Yez5(Yl s1)heap acc key);rewrite F1;exact Q).
destruct(Yez9 X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q1 Fit Tail)as(heap' &rows' & (r&l&Eq&Row&Class&Field&Bounds) &Le&Incl&Own&I2&A2).
exists heap',rows';split;[intros p q Member;destruct(Class p q Member)as[Old|(-> & ->)];[now left|right;exists l;auto]|];split;[exact Le|split;[exact Incl|split;[exists r;split;[exact Row|right;exists l;exact(conj Eq(conj Field Bounds))]|split]]].
+apply(YpB X s0 u);[reflexivity|exact I2].
+lazymatch goal with|-Yjp ?T _ _ _ _ _=>change(Yjp(Yl T)heap' acc rows' R X);replace(Yl T)with(Yl u)by reflexivity end.
exact A2.
Qed.
Theorem YezB {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:Ye7 X s0 s heap rows R out ->Yjp s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
(forall a,Ycz key 20 a ->exists b n,X b n/\YB b n a) ->w2n key+20<=dimword 64 ->evaluate(Yi guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ q c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r/\ (rows ptr r \/ (exists l,ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l))) /\
Ye7 X s0 t heap' rows' R out/\Yjp t heap' acc rows' R X.
Proof.
intros Group Accounts M Key Query Fit Run.
refine(YezA X s0 s t heap rows R out acc key ptr Group Accounts M Key _ Fit Run).
exists(Yu6 rows R X),(YF2 rows);split;[exact(proj2(proj2 Accounts))|split].
- exact(YeNl X s0 s heap rows R out Group).
- intros a W;destruct(Query a W)as(b&n&I&C);exists b,n;exact(conj(or_intror(or_introl I))C).
Qed.
End Qb6b.
Module Qb6c.
Import Base Classical.
Import words.
Import panSem.
Import Qdh Qhz Qoh Qzn Qaq QY Qb6S Qyc Qas Qpr QrI QQe Qcp.
Open Scope N_scope.
Theorem YezC {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr:Ye7 X origin s hp rows R out ->YcM s hp tab parts records zones ->YcM u h tab more rs zs ->Ypc hp parts records zones more rs zs ->Yeyu u ptr records zones rs zs ->
(forall p r,nextrows p r ->rows p r \/exists l,p=ptr/\ptr=hp/\Yj u ptr 16=Word l/\
forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->Yk7 rows R records zones ->Yk7 nextrows R rs zs.
Proof.
intros Group Cat Dir(_&GrowRecords&GrowZones) (Created&NewZones)Registry Apart c k Source.
destruct Cat as(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit]).
assert(Carry:w2n c+k<=w2n hp ->(R c k \/exists p r,rows p r/\YZ r c k) ->
(forall ad,rs ad ->YV ad 40 c k) /\forall b len,YKK rs zs b len ->YV b len c k).
{ intros End Member;destruct(Apart c k Member)as(OldRec&OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p&r&Member&Seg)].
- apply Carry;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|auto].
- destruct(Registry p r Member)as[Was|(l& -> & -> &Field&Ext)].
+apply Carry;[|right;exists p,r;auto].
destruct(proj1(proj1(proj1 Group))p r Was)as(_&_& (_&Ready&_) &_).
exact(proj2(proj2(YB0 s hp r c k Ready Seg))).
+destruct(Ext c k Seg)as(Low&High);split.
*intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b&n&O&Start&End);specialize(Bounds b n O);left;lia.
*intros b len Known;destruct(NewZones b len Known)as[(p&j&Old&Z)|(l' &Seen&Start)].
-- specialize(Limit p j b len Old Z);left;lia.
-- rewrite Field in Seen;injection Seen as<-;right;lia.
Qed.
Theorem YezD {F}(s:state 64 F)hp tab parts records zones rows rows' R R':YcM s hp tab parts records zones ->Yk7 rows R records zones ->
(forall c k,R' c k ->R c k \/w2n hp<=w2n c) ->
(forall p r,rows' p r ->forall c k,YZ r c k ->
(exists old,rows p old/\YZ old c k) \/w2n hp<=w2n c) ->Yk7 rows' R' records zones.
Proof.
intros(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit])Apart Regions Registry c k Source.
assert(New:w2n hp<=w2n c ->(forall ad,records ad ->YV ad 40 c k) /\
forall b len,YKK records zones b len ->YV b len c k).
{ intros Start;split.
- intros ad Old;destruct(Recs ad Old)as(b&n&O&B&E);specialize(Bounds b n O);left;lia.
- intros b len(p&j&Member&Z);specialize(Limit p j b len Member Z);left;lia. }
destruct Source as[L|(p&r&Member&Seg)].
- destruct(Regions c k L)as[Old|Above];[apply Apart;auto|exact(New Above)].
- destruct(Registry p r Member c k Seg)as[(old&O&Sg)|Above];[apply Apart;right;exists p,old;auto|exact(New Above)].
Qed.
End Qb6c.
Module Qb6d.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qas QY Qb6T Qb6S Qb6b Qb6c Qyc.
Theorem YezE {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yxa s ->Ye7 X s0 s hp rows R out ->Yjp s hp acc rows R X ->YcM s hp acc segments records zones ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b n,X b n/\YB b n a) ->
(forall a,Ycz key 20 a ->exists b n,segments b n/\YB b n a) ->Yk7 rows R records zones ->evaluate(Yxa,s)=(Some(panSem.Return ret),t) ->exists u last ptr top nextrows more rs zs r,reached Yxa s after_ensure u/\evaluate(after_ensure,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
Ya u(strlit "ad")ptr/\nextrows ptr r/\rs ptr/\ (rows ptr r \/exists l,ptr=hp/\Yj u ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\Yeyu u ptr records zones rs zs/\Yk7 nextrows R rs zs/\
Ye7 X s0 u top nextrows R out/\ Yjp u top acc nextrows R X/\
Ypc hp segments records zones more rs zs/\YcM u top acc more rs zs/\
Y63 s u segments/\
w2n hp<=w2n top/\(forall k,k<>strlit "ad" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Base Root Inv AI Cat K Fit QX QC Apart Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(reached_root Yxa s)as At;rewrite write_body_shape in At,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Visit&Call1&Post&Tail&Exit&Cl).
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[ProofBatch0071.Q0j.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yi guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[ptr]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ien:Ye7 X s0 en hp rows R out)by exact(YpB X s0 s en hp rows R out eq_refl Inv).
assert(Aen:Yjp en hp acc rows R X)by(change(Yjp(Yl en)hp acc rows R X);exact AI).
assert(Cen:YcM en hp acc segments records zones)by exact(Yuc s en hp acc segments records zones eq_refl Cat).
destruct(YezB X s0 en mid hp rows R out acc key ptr Ien Aen Ms eq_refl QX Fit Call1)as(top&nextrows&Class&Le&Inc& (r&Fresh&Origin) &Ig&Ag).
pose proof(proj2 Inv)as(_&_&_&_&_&H&Al&Limit).
change(reached Yxa s(Yi guestFn_bal_ensure_account)en)in Visit.
destruct(Yeyw initial en mid hp acc segments records zones key ptr M Base(Yn _ _ _ _ _ _ Root Visit)Cen Al Limit eq_refl QC Fit Call1)as(stop&more&rs&zs&AS&Span&Rec&Ext&Agree&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_&_&_&_&_&Ph&_);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end;exists u,last,ptr,stop,nextrows,more,rs,zs,r.
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply Yvi|split;[exact Fresh|split;[exact Rec|split;[exact Origin|split;[exact Private|split;[exact(YezC X s0 s mid hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart)|]]]]]]]]].
split;[exact(YpB X s0 mid u stop nextrows R out eq_refl Ig)|split;[change(Yjp(Yl u)stop acc nextrows R X);exact Ag|split;[exact Growth|split;[exact(Yuc mid u stop acc more rs zs eq_refl Final)|split;[exact Agree|split;[exact Le|intros name Other;unfold u;rewrite Ynr by exact Other;reflexivity]]]]]].
Qed.
End Qb6d.
Module Qb6e.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb6Y QrI Qaxd Qme.
Theorem YezF {F} X(s0 s t:state 64 F)heap rows R out rec0 r0 key w ret:let a0:=table_arrays_at r0 in
Ye7 X s0 s heap rows R out ->rows rec0 r0 ->YoU(Yx r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(YcX a0)(Qas.table_stride r0)key 32 ->mapped s ->Ya s(strlit "t")(Yx r0) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r1,(forall c k,YZ r1 c k ->YZ r0 c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\Yx r1=Yx r0/\Ye7 X s0 t stop(Y32 rows rec0 r1)R out.
Proof.
intros a0(G&Reg)H0 Rel M T K V Rv Run.
pose proof G as((Rows&_) &_);destruct(Rows rec0 r0 H0)as(_&_& (B32&Row&Apart&Owned) &_).
pose proof Reg as(Below&_&_&_&_&Hp&Al&Limit).
rewrite<-B32 in Rel,Owned.
destruct(YeKd s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' &Out).
pose proof(Ykr s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->YB b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1&B2&B3).
exact(Frame b len x B1 B2 B3(proj1(Yfk R r0)Apart b len Rb)Cx). }
destruct(YGG(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&H&Grows&Fits).
destruct(YYQ s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h&P&Ah).
rewrite H in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Reg':Y6A t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia)Keep).
destruct Rows' as[Same|(nodes&order&stop' &H' &_&Grown)].
- exists stop,r0;split;[intros;left;assumption|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeNH X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(YqT t heap stop r0 Same Grows)|split;[exact Apart|rewrite<-B32;exact Out]]].
- unfold Yo in H';rewrite H in H';injection H' as<-.
set(r1:=Qp2.relocated_row r0 heap nodes order).
pose proof Grown as((_&_&_& (_&_&_&_&_&pos' &nx&lv&sl&Lay' &_)) &_).
unfold r1,Qp2.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yx]in Lay'.
pose proof Lay' as((_&NR&_) &_&KN&_).
assert(Segs:forall c k,YZ r1 c k ->YZ r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold YZ,YJ8,YtA,r1,Qp2.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yx]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeNH X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite<-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_&_&B3);left;lia.
Qed.
End Qb6e.
Module Qb6f.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi QQe Qip Qdk QaS Qp2 QtF.
Import Q8n Qpr Qaxd Qme Qb6K Qoy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb6e.
Theorem YezG {F} X(s0 s u:state 64 F)rows rec0 r heap R out key:let tab:=Yx r in
Ye7 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->YoU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcX(table_arrays_at r))(Qas.table_stride r)key 32 ->evaluate(YeK1,s)=(None,u) ->exists stop R1 r1,(forall c k,R1 c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YZ r1 c k ->YZ r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\(forall b len,R b len ->R1 b len) /\Yx r1=tab/\Ye7 X s0 u stop(Y32 rows rec0 r1)R1 out/\
R1 heap 24/\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold YeK1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(Yrh _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(Ie:Ye7 X s0 en1 heap rows R out)by(apply(YpB X s0 s);[reflexivity|exact Inv]).
destruct(Yeyn X s0 en1 u4 rows heap R out val Ie Me(YeNK X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)as(data&hp&DataAbove& -> &Grow&Inv1&Rh&Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in*.
assert(Iw:Ye7 X s0 w hp rows(YeJP R heap data)out)by(apply(YpB X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Ynr by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Ynr by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply Yvi).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Ynr by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&_&_&_&_&C4&_).
assert(Mw:mapped w)by(split;[change(code u4=Yh);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeK5 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Ye7 X s0 en2 hp rows(YeJP R heap data)out)by(apply(YpB X s0 w);[reflexivity|exact Iw]).
destruct(YezF X s0 en2 z hp rows(YeJP R heap data)out rec0 r key heap v Ie2 H0(YeNC _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Regions&Grow2&Addr&Inv2).
exists stop,(YeJP R heap data),r1;split;[intros b k[Old|[[->_]|[->_]]];auto;right;lia|split;[intros c k Seg;destruct(Regions c k Seg);[left;assumption|right;lia]|]]. split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(YpB X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.
End Qb6f.
Module Qb6g.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb6Y QrI Qaxj QdH.
Theorem YezH {F} X(s0 s u:state 64 F)rows heap R out l idx nv ret:Ye7 X s0 s heap rows R out ->mapped s ->R l 24 ->FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->evaluate(YeK4,s)=(Some(panSem.Return ret),u) ->exists stop R',(forall b k,R' b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Ye7 X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z2&u6&Args&Look&Body&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact M.
assert(Ie:Ye7 X s0 en heap rows R out)by(apply(YpB X s0 s);[reflexivity|exact Inv]).
destruct(YeNR X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)as(stop&base&slots&ptr& -> &Grow&Inv2&Rb&Start&End&Slots&Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in*.
assert(I6:Ye7 X s0 s6 stop rows(YeJW R heap base slots)out)by(apply(YpB X s0 z2);[reflexivity|exact Inv2]).
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply Yvi).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite Ynr by discriminate;exact V).
clearbody s6.
destruct(YaD(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7&Store&Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybe s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_&Below6&_).
destruct(Below6 base(slots*40)Rb)as(_&_&B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(YLG _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite Yq by lia;lia)Width Store)as(GlobS&Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom&_&Endian&_).
pose proof(proj2(Ybl _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite Yq by lia;reflexivity).
pose proof(YeO1 X s0 s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia)ltac:(lia)ltac:(lia)Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(YeJW R heap base slots);split;[intros b k[P|[-> [_ Above]]];auto|]. split;[exact Grow|split;[exact Incl|]].
apply(YpB X s0 u7);[reflexivity|exact I7].
Qed.
End Qb6g.
Module Qb6h.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi QQe Qip Qdk QaS Qp2 QtF.
Import Q8n Qpr Qaxd Qme Qb6K Qoy.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb6f Qb6g Qaxj.
Theorem YezI {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret:let tab:=Yx r in
Ye7 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->YoU tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcX(table_arrays_at r))(Qas.table_stride r)key 32 ->evaluate(YUG,s)=(Some(panSem.Return ret),z) ->exists stop R' r',(forall c k,R' c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YZ r' c k ->YZ r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Yx r'=tab/\Ye7 X s0 z stop(Y32 rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yh)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Ye7 X s0 en heap rows R out)by(apply(YpB X s0 s);[reflexivity|exact Inv]).
pose proof(Yx2 en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply Yvi).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Ynr by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Ye7 X s0 s2 heap rows R out)by(apply(YpB X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Ynr by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply Yvi).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nm Nl;unfold s2;rewrite Ynr by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaD YeK3 YeK4 _ _ _ eq_refl Run2)as(u3&Choice&Up).
unfold YeK3 in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.Q0j.loc]in Choice.
destruct(YK0 en z1 val Get)as[Missing|(st&v&_&_&Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3&_&_&_&_&_&C3&_).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(YezG X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)as(stop1&R1&r1&ListOrigin&RowOrigin&Grow1&Incl1&Addr1&I3&Rh&Lu3&Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(YezH X s0 u3 u2(Y32 rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop&R' &FinalOrigin&Grow&Incl&I4).
exists stop,R',r1;split;[intros c k S;destruct(FinalOrigin c k S)as[P|P];[exact(ListOrigin c k P)|right;lia]|split;[exact RowOrigin|]]. split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(YpB X s0 u2);[reflexivity|exact I4].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Yrw en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YeJi en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YMX en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Ye7 X s0 s3 heap rows R out)by(apply(YpB X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply Yvi).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Ynr,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Ynr,Os2 by discriminate;exact V).
clearbody s3.
destruct(YezH X s0 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop&R' &FinalOrigin&Grow&Incl&I4).
exists stop,R',r;split;[exact FinalOrigin|split;[intros;auto|]]. split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(YpB X s0 u2);[reflexivity|exact(YeNL X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End Qb6h.
Module Qb6i.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb6Y QrI QpA Qaxk Qb6h Qaxj.
Theorem YezJ {F} X(s0 s3 last:state 64 F)heap1 rows1 R out acc w r slot idx nv ret:Ye7 X s0 s3 heap1 rows1 R out ->Yjp s3 heap1 acc rows1 R X ->rows1 w r ->mapped s3 ->Ya s3(strlit "t")(Yx r) ->Ya s3(strlit "slot")slot ->Ya s3(strlit "idx")idx ->FLOOKUP(locals s3)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Ycz slot 32 a ->exists b n,X b n/\YB b n a) ->evaluate(YUG,s3)=(Some(panSem.Return ret),last) ->exists top R' r',(forall c k,R' c k ->R c k \/w2n heap1<=w2n c) /\
(forall c k,YZ r' c k ->YZ r c k \/w2n heap1<=w2n c) /\
w2n heap1<=w2n top/\(forall b len,R b len ->R' b len) /\Yx r'=Yx r/\
Ye7 X s0 last top(Y32 rows1 w r')R' out/\ Yjp last top acc(Y32 rows1 w r')R' X.
Proof.
intros I3 A3 Hr M3 T3 K3 Id3 V3 Shp QS Rest.
destruct A3 as(Acc3&Base3&AS3);destruct(YJ6 _ _ _ _ _ AS3)as(ks&ns&ord&half&AT).
set(Y:=YtA acc ks ns ord(2*half)24).
assert(W:YeNs heap1 rows1 R Y).
{ intros c k Seg;destruct(YeNr s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1&C2&C3&Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YeNt X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(YeO4 _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(YezI _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)as(stop&R' &r' &Lists&Segs&Le&InclR&Addr&I4).
pose proof I3 as((_&_&Fz3) &_).
pose proof I4 as((_&XS4&Fz4) &_).
pose proof(YeNu X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4&_&Be4&_).
set(rows2:=Y32 rows1 w r')in*.
assert(AT4:accounts_at last stop acc(Yu6 rows2 R' X)(YF2 rows2)ks ns ord half).
{ apply(Y9e s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply Y8G;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_&_&_&ApR&ApRows).
destruct O as[Rb|[Xb|(rec&q&H& [S'|(-> & ->)])]].
+exact(ApR b0 n0 Rb).
+destruct(YeNr s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_&_&_&Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+exact(proj1(ApRows rec q H)b0 n0 S').
+exact(proj2(ApRows rec q H)).
- intros v(q&Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yar(strlit "bal_accounts")Yhr Entries(YUG,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,R',r';split;[exact Lists|split;[exact Segs|split;[exact Le|split;[exact InclR|split;[exact Addr|split;[exact I5|]]]]]].
split;[rewrite GA;exact Acc3|split;[exact Base3|exact(Y2G _ _ _ _ _ _ _ _ _ AT4)]].
Qed.
End Qb6i.
Module Qb6j.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qaxk QaY Qaxj QpA QQe Qas Qb6N Qb6h Qb6i.
Theorem YezK {F} X(s0 s t:state 64 F)hp rows R out acc ad r slot idx nv ret:mapped s ->Yjp s hp acc rows R X ->Ye7 X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Ycz slot 32 a ->exists b n,X b n/\YB b n a) ->evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->exists top R' r',(forall c k,R' c k ->R c k \/w2n hp<=w2n c) /\
(forall c k,YZ r' c k ->YZ r c k \/w2n hp<=w2n c) /\
w2n hp<=w2n top/\(forall b len,R b len ->R' b len) /\Yx r'=Yx r/\
Ye7 X s0 t top(Y32 rows ad r')R' out/\Yjp t top acc(Y32 rows ad r')R' X.
Proof.
intros M AI Inv Hr Ad Slot Index Value Shape Query Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv&last&Read&Rest& ->).
pose proof Inv as(((Rows&_) &_&Frozen) &_);destruct(Rows ad r Hr)as(Field&InDom&_).
cbn[ProofBatch0071.Q0j.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as<-.
set(u:=set_var(strlit "t")(Val(Word(Yx r)))s)in*.
assert(Iu:Ye7 X s0 u hp rows R out)by exact(YpB X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yx r))by(unfold u,Ya;apply Yvi).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Ynr by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Ynr by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Ynr by discriminate;exact Value).
assert(Au:Yjp u hp acc rows R X)by(change(Yjp(Yl u)hp acc rows R X);exact AI).
destruct(YezJ X s0 u last hp rows R out acc ad r slot idx nv ret Iu Au Hr M T K I V Shape Query Rest)as(top&R' &r' &Lists&Segs&Grow&Incl&Addr&Post&Acc).
exists top,R',r';split;[exact Lists|split;[exact Segs|split;[exact Grow|split;[exact Incl|split;[exact Addr|]]]]].
split;[apply(YpB X s0 last);[reflexivity|exact Post]|change(Yjp(Yl last)top acc(Y32 rows ad r')R' X);exact Acc].
Qed.
End Qb6j.
Module Qb6k.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qb6E Qb6F Qb6I Qjs Qzn QdW QA6 QaP QpA Qas Qag Qb6J Qb6O Qb6U Qyc Qb6d Qb6j Qb6c QQe.
Theorem YezL {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yxa s ->Ye7 X s0 s hp rows R out ->Yjp s hp acc rows R X ->YcM s hp acc parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->w2n key+20<=dimword 64 ->(forall a,Ycz key 20 a ->exists b n,X b n/\YB b n a) ->
(forall a,Ycz key 20 a ->exists b n,parts b n/\YB b n a) ->
(forall a,Ycz slot 32 a ->exists b n,X b n/\YB b n a) ->Yk7 rows R records zones ->evaluate(Yxa,s)=(Some(panSem.Return ret),t) ->exists top more rs zs nextregions nextrows,w2n hp<=w2n top/\Ypc hp parts records zones more rs zs/\YcM t top acc more rs zs/\Yk7 nextrows nextregions rs zs/\Ye7 X s0 t top nextrows nextregions out/\Yjp t top acc nextrows nextregions X.
Proof.
intros M Base Root Inv AI Cat Ad Sl Id V Shape Fit Addr Qc Qs Sites Run.
destruct(YezE X initial s0 s t hp rows R out acc key ret parts records zones M Base Root Inv AI Cat Ad Fit Addr Qc Sites Run)as(u&last&ptr&h&nextrows&more&rs&zs&r&Site&Tail&Exit&Ptr&Row&Member&Origin&Created&Private&Iu&Au&Growth&Dir&Agree&PrefixGrow&Loc).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Mu.
pose proof(Yez0 X s0 s u hp h rows nextrows R out acc parts records zones more rs zs ptr r Inv Cat Au Row Dir Origin Growth Created Sites)as Disjoint.
assert(K:Ya u(strlit "slot")slot)by(unfold Ya;rewrite Loc by discriminate;exact Sl).
assert(I:Ya u(strlit "idx")idx)by(unfold Ya;rewrite Loc by discriminate;exact Id).
assert(Val:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(rewrite Loc by discriminate;exact V).
destruct(YezK X s0 u last h nextrows R out acc ptr r slot idx nv ret Mu Au Iu Row Ptr K I Val Shape Qs Tail)as(top&R' &r' &ListOrigin&RowOrigin&Grow&Inc&Same&Final&Accounts).
pose proof(proj2 Final)as(_&_&_&_&_&Post&_).
pose proof(proj2 Iu)as(_&_&_&_&_&H&Al&Limit).
assert(Keep:forall b len,Yen u h acc more rs zs b len ->forall a,YB b len a ->memory last a=memory u a).
{ intros b len Piece a Cell;destruct(Ynk u h acc more rs zs Dir b len Piece)as(Low&Width&Bound).
destruct(Disjoint b len Piece)as(Diff&Lists).
refine(Yeyr X s0 u last h nextrows R out ptr r slot idx nv ret b len a Mu Iu Row Ptr K I Val Shape Qs Low Width Bound Cell Diff _ Tail).
intros c k Only;pose proof(Lists c k Only);unfold YB,YV in*;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Be&_).
assert(Name:FLOOKUP(globals last)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts")).
{ exact(Yar _ _(proj1 accounts_key_preserved)(after_ensure,u)(proj1 Mu)eq_refl _ _ Tail). }
assert(Done:YcM last top acc more rs zs).
{ apply(Yps u last h top acc more more rs zs Dir Mu D Be Post Grow(or_introl eq_refl)Name).
intros b n P a W;exact(Keep b n P a W). }
set(postrows:=Y32 nextrows ptr r').
assert(Separated:Yk7 postrows R' rs zs).
{ refine(YezD u h acc more rs zs nextrows postrows R R' Dir Private ListOrigin _).
intros p q[(Ne&Old)|(-> & ->)]c k Seg.
- left;exists q;auto.
- destruct(RowOrigin c k Seg)as[Was|Above];[left;exists r;auto|right;assumption]. }
exists top,more,rs,zs,R',postrows;split;[lia|split;[exact Growth|split;[exact(Yuc last t top acc more rs zs Exit Done)|split;[exact Separated|split]]]].
- apply(YpB X s0 last);[exact Exit|exact Final].
- change(Yjp(Yl t)top acc postrows R' X);rewrite Exit;exact Accounts.
Qed.
End Qb6k.
Module QBG.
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
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qa7 QWw Qay3 Qfj QvJ Qag Qkm QHb Qxz Q7c QG.
Local Abbreviation Yg0:=(YhH true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydm Yg0=true/\keeps_key(strlit "ts")YAa Yg0=true.
Proof. split;reflexivity. Qed.
Import QbF QaA QHb ProtectedGlobal Qab QZ QL8 Qb6A QeJ Qx2 QfG Qb6C QiG Qjs.
Import panLang.
Import QaP Q6b QjO Qb6D QDs Qb6E Qb6J Qb6I Q0j Qpr Qaxm Qaxk QpA QrI Qaxj QQe QXC QdB Qb3 QiG Qb6A QG Qhz QeJ Qep.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Local Definition add_names:=Eval vm_compute in grow_preparation 18[strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:forallb(fun k=>forallb(Qag.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member Yxa)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb6P QdW Qb6E Qhz QrI Qb6W Qyc QjH Qb6X Qb6k.
Definition YCw {F} X(s:state 64 F)dir out hp(parts:word 64->N->Prop)records zones:=exists origin registry regions,Ye7 X origin s hp registry regions out/\ Yjp s hp dir registry regions X/\Yk7 registry regions records zones.
End QBG.
Module Q22.
Import Base Classical.
Import words.
Import panSem.
Import QzZ QmF QnH QcC QaH Qdi QdO QY Qcp.
Open Scope N_scope.
Lemma YezM {F}(s:state 64 F)hp dir parts(records:word 64->Prop):Ynv s hp dir 20 24 parts(fun _ p=>records p) ->Yhc s dir(n2w 20*n2w 8)%w records.
Proof.
intros[(ks&ns&ord&half&Layout&Head&_) |(_&Vals)].
- destruct Layout as(_&_&_&_&_&_&_&_&Nodes&_).
exists ns,(n2w 1);split;[exact Nodes|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v Small;change(0<w2n i<1)in Small;lia.
- destruct Vals as(ns&nx&Nodes&Next&Values);exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v I Tag Value;exact(Values i v I Tag Value s(fun _ _ _ _ _=>eq_refl)).
Qed.
Theorem YezN {F}(s:state 64 F)hp dir parts other(records extra:word 64->Prop):Ynv s hp dir 20 24 parts(fun _ p=>records p) ->Ynv s hp dir 20 24 other(fun _ p=>extra p) ->Ynv s hp dir 20 24 parts(fun _ p=>records p/\extra p).
Proof.
intros[Empty|(Live&ns&nx&Ns&Nx&Vals)]More;[now left|right;split;[exact Live|]].
destruct(YezM s hp dir other extra More)as(nodes&next&D&E&Added).
destruct D as(_&D),E as(_&E);rewrite(proj2 Ns)in D;injection D as<-;rewrite(proj2 Nx)in E;injection E as<-.
exists ns,nx;split;[exact Ns|split;[exact Nx|]].
intros i v I Tag Value u Kept;exact(conj(Vals i v I Tag Value u Kept)(Added i v I Tag Value)).
Qed.
End Q22.
Module QEE.
Import Base Classical.
Import words.
Import panSem.
Import Qoh Qzn Qf7 QY Qad Qdh Qaq Q22.
Open Scope N_scope.
Definition YGT(az bz:YAx):YAx:=fun ad kind b len=>YwU(az ad kind)b len/\YwU(bz ad kind)b len.
Lemma YezO {F}(s:state 64 F)az bz ad kind:let off:=Yv8 kind in let width:=Yw9 kind in
YKx s(az ad kind)ad off width ->YKx s(bz ad kind)ad off width ->YKx s(YGT az bz ad kind)ad off width.
Proof.
intros off width(l&buf&n&cap&Slot&Vec&Used&Pos&Width&Lo&More&End&Header&Data)
(l' &buf' &n' &cap' &Slot' &Vec' &Used' &Pos' &_&_&_&End' &Header' &Data').
rewrite Slot in Slot';injection Slot' as<-.
pose proof Vec as(V0&V8&V16);destruct Vec' as(V0' &_&V16').
rewrite V0 in V0';injection V0' as<-;rewrite V16 in V16';injection V16' as E.
assert(C:cap<dimword 64/\cap'<dimword 64)by(pose proof(w2n_lt Yz);nia).
rewrite !N.mod_small in E by lia;subst cap'.
exists l,buf,n,cap;split;[exact Slot|split;[exact Vec|split;[exact Used|split;[exact Pos|split;[exact Width|split;[exact Lo|split;[exact More|split;[exact End|split]]]]]]]].
- exists l,24;split;[exact(conj Header Header')|lia].
- exists buf,(cap*width);split;[exact(conj Data Data')|lia].
Qed.
Theorem YezP {F}(s:state 64 F)hp parts other records extra az bz:account_list_catalog s hp parts records az ->account_list_catalog s hp other extra bz ->account_list_catalog s hp parts(fun p=>records p/\extra p)(YGT az bz).
Proof.
intros[L R C A P B] [L' R' C' A' P' B'];constructor.
- intros ad[Known Other]k;apply(YezO s az bz ad k(L ad Known k)(L' ad Other k)).
- intros ad[Known _];exact(R ad Known).
- intros ad k b len[Known _] [(v&n&Z&Low&High)_].
destruct(C ad k v n Known Z)as(x&size&Own&Start&End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len[Known _] [Other _] [(v&n&Z&Low&High)_].
destruct(A ad peer k v n Known Other Z);unfold YV;lia.
- intros ad peer k j[Known _] [Other _]Ne b len q size[(v&n&Z&Low&High)_] [(w&m&Q&Start&End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YV;lia.
- intros ad k b len[Known _] [(v&n&Z&Low&High)_];specialize(B ad k v n Known Z);lia.
Qed.
Theorem YezQ {F}(s:state 64 F)hp dir parts other records extra az bz:YcM s hp dir parts records az ->YcM s hp dir other extra bz ->YcM s hp dir parts(fun p=>records p/\extra p)(YGT az bz).
Proof.
intros(H&Name&Low&Bounds&Index&Lists)(_&_&_&_&Index' &Lists').
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- exact(YezN s hp dir parts other records extra Index Index').
- exact(YezP s hp parts other records extra az bz Lists Lists').
Qed.
End QEE.
Module Qb6l.
Import Base Classical.
Import words.
Import panSem.
Import QEE QeJ QjH QBG Qdh QaI Qq7 Qd8 Qep Qzn QtL Qez QkS Qyc Qaq QQr Qae QY Qad.
Open Scope N_scope.
Theorem YezR {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X out hp privateParts privateRecords privateZones:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YcM s hp dir privateParts privateRecords privateZones ->YCw X s dir out hp privateParts privateRecords privateZones ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw X s dir out).
Proof.
intros(T&h&parts&records&zones&old&fresh&index&H&Dir&B&Tx&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Private(origin&registry&R&Before&Accounts&Own).
pose proof(proj1 Private)as P;unfold Yo in H,P;rewrite H in P;injection P as<-.
set(rs:=fun p=>records p/\privateRecords p);set(zs:=YGT zones privateZones).
assert(Protect:forall b k,Ycx parts records zones b k ->Ycx parts rs zs b k).
{ intros b k(C&A&Z);split;[exact C|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v&size&Known&Lower&Upper)_];destruct(Z p j v size O Known);unfold YV;lia. }
assert(JoinDir:YcM s h dir parts rs zs)by exact(YezQ s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:Ywb dir rs zs floor).
{ destruct Floor as(Low&FloorRecord&Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q&len&Known&L&U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YAN s h parts rs zs msg).
{ destruct Heat as(C&warm&W&Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Live&Tab);split;[exact Live|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:Yk7 registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR&PZ);split;[intros p[_ O];exact(PR p O)|].
intros b len(p&j& [_ O] &_&q&size&Z&Low&High).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YV;lia. }
split;[exact T|exists h,parts,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|exists origin,registry,R;auto].
Qed.
End Qb6l.
Module Qb6m.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QauY Qab Qb3 Qc5 QcX Qfc QkB Q1f QauG QaAi Qap Qbm Qay Qaa QpR QeY QdS QatM QatV Q4L.
Lemma YezS {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:mapped s ->YcM s hp tab segments records zones ->records ad ->eval s(RField 1(loc "m"))=Some(ValWord ad) ->Ya s(strlit "which")(n2w(Yv8 k)) ->Ya s(strlit "esz")(n2w(Yw9 k)) ->Ya s(strlit "idx")idx ->evaluate(YeE6 false,s)=(Some(panSem.Return rv),t) ->forall a,(forall p len,zones ad k p len ->YV a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir A Read Off Width Id Run a0 Away.
destruct(Ydv _ _ _ _ _(Ymq(YeDx false)eq_refl)Run)as(u&Step&End).
destruct(Yc5 s u None(strlit "bal_list_remove_idx")(YeDw false)Step)as(b&ls&sh&v&fin& (vs&Args&Look&Tick) &Call&Frame&Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(Yw9 k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as<-.
destruct(Yg4 _ _ _ E)as(l& ->).
destruct(Yb5H s _ l E)as(a&Addr&_&Cell);destruct(YA8 s _ _ _ Addr)as(p&delta&P&D&Eq).
rewrite Read in P;injection P as<-;change(eval s(loc "which")=Some(ValWord(n2w(Yv8 k))))in Off;rewrite Off in D;injection D as<-;injection Eq as ->.
assert(Decl:FLOOKUP Yh(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yi guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(YeAz s(zones ad k)ad(Yv8 k)(Yw9 k)l hp(catalog_lists _ _ _ _ _ Lists ad A k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Lists ad k p len A Z))as(d&n&cap&Order&Before&Old& (p&len&P&PL&PH) & (q&size&Q&QL&QH) & (Words&Used&Cap&WidthPos&Span&Rest)).
destruct Words as(Data&Count&Capacity).
assert(Small:Yw9 k+32<dimword 64/\ w2n d+n*Yw9 k<=dimword 64)by(change(w2n Yz)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;destruct k;cbn[Yw9]in*;nia).
assert(Diff:a0<>(l+n2w 8)%w).
{ intros Eq;subst a0;specialize(Away p len P);unfold YV in Away;rewrite(Yq l 8)in Away by(pose proof(w2n_lt d);lia);lia. }
assert(Outside:w2n a0+8<=w2n d \/w2n d+n*Yw9 k<=w2n a0).
{ specialize(Away q size Q);unfold YV in Away;nia. }
pose proof(Ye1z entry fin l d n(Yw9 k)v(proj1 M)eq_refl eq_refl Data Count WidthPos(proj1 Small)(proj2 Small)Call a0 Diff Outside)as Keep.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
change(memory(Yl u)a0=memory s a0);rewrite Frame;exact Keep.
Qed.
End Qb6m.
Module Qb6n.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QauY Qab Qb3 Qc5 QcX Qfc QkB Q1f QauG QaAi Qap Qbm Qay Qaa QpR QdS QauZ QuP QGA QYq Qac QatB Qb6m.
Theorem YezT {F}(s t:state 64 F)hp tab segments records zones k key idx rv:mapped s ->YcM s hp tab segments records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yv8 k)) ->Ya s(strlit "esz")(n2w(Yw9 k)) ->Ya s(strlit "idx")idx ->evaluate(Yi guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->forall a,(forall ad p len,records ad ->zones ad k p len ->YV a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir Key Off Width Id Run a0 Away;pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root(YeE8 false)s)Run)as(vs&b&ls&rt&val&z&last&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[YeE1 YeE2 extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in*end.
pose proof(Yx2 get z _(proj1 M)Call)as Fr.
destruct(YK0 _ _ _ Call)as[->|(st&v&Site&LoadedValue& ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[YeE0 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeE7 evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeE4 false))in Tail;cbn[YeE4 YeE0 YeE3 evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeE6 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-.
change(memory(Yl t)a0=memory(Yl s)a0);rewrite Exit;change(memory(Yl z)a0=memory(Yl s)a0);now rewrite Fr.
- destruct(Yg4 _ _ _ LoadedValue)as(ad& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn[YeE0 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeE7 evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeE4 false))in Tail;cbn[YeE4 YeE0 YeE3 evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeE6 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(YeE6 false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(YeAd s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&Values).
pose proof(YMX get z tab key ad records(proj1 M)eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn[YeE0 set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(memory(Yl t)a0=memory s a0);rewrite Exit.
transitivity(memory entry a0);[|change(memory(Yl z)a0=memory(Yl s)a0);now rewrite Fr].
refine(YezS entry last hp tab segments records zones k ad idx rv(path_mapped _ _ _ _ M At)
(Yuc s entry hp tab segments records zones Fr Dir)A _ _ _ _ Tail a0(fun p len Z=>Away ad p len A Z)).
+cbn[eval loc];rewrite Row;reflexivity.
+unfold Ya;rewrite Local by discriminate;exact Off.
+unfold Ya;rewrite Local by discriminate;exact Width.
+unfold Ya;rewrite Local by discriminate;exact Id.
Qed.
End Qb6n.
Module Qb6o.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiN Qpr QrI QpA QQe QXC Qkm Qaxm Qae Qiv Qfp Qad Qaq QaP Qas Qzn Qyc QBG QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.
Theorem YezU {F} X Y(origin s t:state 64 F)hp top rows R out dir ks ns ord half parts records zones:Ye7 X origin s hp rows R out ->Yk7 rows R records zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->sourceBase<=w2n dir ->accounts_at s hp dir(Yu6 rows R X)(YF2 rows)ks ns ord half ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n a,Yu6 rows R(fun _ _=>False)b n ->YB b n a ->memory t a=memory s a) ->
(forall b n a,YtA dir ks ns ord(2*half)24 b n ->YB b n a ->memory t a=memory s a) ->YeNF Y top rows R ->YvO(Yu6 rows R Y)dir 24 ks ns ord(2*half) ->YCw Y t dir out top parts records zones.
Proof.
intros((G&_&_) &Reg)Private Acc Low AT H Al Span Dom Byte Name Keep Table Sep DirSep.
assert(Empty:Y9c(fun _ _=>False)s s hp rows R).
{ split;[exact G|split;intros b n Bad;contradiction]. }
pose proof(YeNk(fun _ _=>False)s s t hp top rows R Empty(proj1 Span)Dom Byte Keep)as After.
exists t,rows,R;split;[split|split;[|exact Private]].
- split;[exact(proj1 After)|split;[exact Sep|intros b n a O W;reflexivity]].
- apply(regions_kept s t hp top R out Reg H Al Span);intros b n a L C;exact(Keep b n a(or_introl L)C).
- split;[rewrite Name;exact Acc|split;[exact Low|]];apply(Y2G t top dir _ _ ks ns ord half).
exact(Y9e s t hp top dir _ _ _ _ ks ns ord half AT(proj1 Span)Dom Byte Table DirSep(fun _ V=>V)).
Qed.
End Qb6o.
Module Qb6p.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QauY Qab Qb3 Qc5 QcX Qfc QkB Q1f QauG QaAi Qap Qbm Qay Qaa QpR QdS QauZ QuP QGA QYq Qac QatB Qb6m Qb6n QOG Qb6o QBG Qyc QpA QrI Qpr QQe Qas Q4L QaP Qaua Q22 QBN Qfp QnH.
Theorem YezV {F} X(origin s:state 64 F)hp dir registry R out parts records zones:Ye7 X origin s hp registry R out ->Yjp s hp dir registry R X ->Yk7 registry R records zones ->YcM s hp dir parts records zones ->let kept:=fun rec r=>registry rec r/\records rec in
Ye7 X origin s hp kept R out/\ Yjp s hp dir kept R X/\Yk7 kept R records zones.
Proof.
intros((Group&Sep&Frozen) &Regions) (Name&Base&Accounts)Private(_&_&_&_&Index&Lists)kept.
assert(Sub:forall b n,Yu6 kept R X b n ->Yu6 registry R X b n).
{ intros b n[L|[L|(rec&r& (Row&Member) &Layout)]];[now left|right;now left|right;right;exists rec,r;auto]. }
split.
- split;[split|exact Regions].
+destruct Group as(Each&Pair);split;[intros rec r(Row&_);exact(Each rec r Row)|intros rec r ptr q(Row&_) (Other&_);exact(Pair rec r ptr q Row Other)].
+split;[|exact Frozen]. intros b n Xb;destruct(Sep b n Xb)as(Floor&Width&End&Ap&Rows).
split;[exact Floor|split;[exact Width|split;[exact End|split;[exact Ap|]]]];intros rec r(Row&_);exact(Rows rec r Row).
- split;[split;[exact Name|split;[exact Base|]]|].
+destruct(YJ6 s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
apply(Y2G _ _ _ _ _ ks ns ord half).
destruct AT as[(Ly&H&Empty&Min&K&Nn&O&End&S)|
(pos&next&S&Ready&Nx&Eq&Min&K&Nn&O&End&nodes&last&Ns&Last&Vals)].
*left;do 8(split;[assumption|]);intros b n B;exact(S b n(Sub b n B)).
*right;exists pos,next;split;[intros b n B;exact(S b n(Sub b n B))|].
do 8(split;[assumption|]).
destruct(YezM s hp dir parts records Index)as(nodes' &last' &N' &L' &Alloc).
destruct N' as(_&N'),L' as(_&L');rewrite(proj2 Ns)in N';injection N' as<-;rewrite(proj2 Last)in L';injection L' as<-.
exists nodes,last;split;[exact Ns|split;[exact Last|]].
intros i v I Tag Value;destruct(Vals i v I Tag Value)as(r&Row);exists r;exact(conj Row(Alloc i v I Tag Value)).
+intros c k[List|(rec&r& (Row&_) &Seg)];apply(Private c k);[now left|right;exists rec,r;auto].
Qed.
End Qb6p.
Module Qb6q.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QauY Qab Qb3 Qc5 QcX Qfc QkB Q1f QauG QaAi Qap Qbm Qay Qaa QpR QdS QauZ QuP QGA QYq Qac QatB Qb6m Qb6n QOG Qb6o QBG Qyc QpA QrI Qpr QQe Qas Q4L QaP Qaua Qb6p Qhz QBD QdW QwL Qcp.
Theorem YezW {F} X(s t:state 64 F)hp top dir out parts records zones more rs zs ad kind:YCw X s dir out hp parts records zones ->YcM s hp dir parts records zones ->YcM t top dir more rs zs ->Ypc hp parts records zones more rs zs ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->records ad ->
(forall a,w2n a+8<=w2n hp ->(forall p len,zones ad kind p len ->YV a 8 p len) ->memory t a=memory s a) ->YCw X t dir out top more rs zs.
Proof.
intros(origin&rows&R&Before&AI&Private)Dir Final(_&GrowRecords&GrowZones)Al Span Dom Byte Rec Keep.
destruct(YezV X origin s hp dir rows R out parts records zones Before AI Private Dir)as(Group& (Name&Base&Accounts) &Apart).
set(registry:=fun rec r=>rows rec r/\records rec)in*.
destruct(YJ6 s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
assert(Below:forall b n,Yu6 registry R(fun _ _=>False)b n ->w2n b+n<=w2n hp).
{ intros b n[L|[[]|(rec&r&Member&Seg)]];[exact(proj2(proj2(proj1(proj2 Group)b n L)))|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_&_& (_&Ready&_) &_&_&End).
destruct Seg as[S|(-> & ->)];[exact(proj2(proj2(YB0 s hp r b n Ready S)))|exact End]. }
assert(NewApart:Yk7 registry R rs zs).
{ intros b n S;pose proof(Apart b n S)as(OldR&OldZ).
assert(B:w2n b+n<=w2n hp)by(apply Below;destruct S as[L|(p&r&M&T)];[now left|right;right;exists p,r;auto]).
split;[intros p P;destruct(GrowRecords p P);[apply OldR;assumption|right;lia]|intros p len P;destruct(GrowZones p len P);[apply OldZ;assumption|right;lia]]. }
refine(YezU X X origin s t hp top registry R out dir ks ns ord half more rs zs Group NewApart Name Base AT(proj1 Final)Al Span Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _ _ _).
- intros b len a Phys Cell;apply Keep;[specialize(Below b len Phys);unfold YB in Cell;lia|].
intros p size Zone;assert(Seg:YV p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Apart b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- exact(proj2(Apart b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad kind p size(proj2 Member)Rec Zone)as A;unfold YV in*;lia. }
unfold YB in Cell;unfold YV in*;lia.
- intros b len a Seg Cell;apply Keep.
+destruct(YV5 s hp dir _ _ ks ns ord half b len AT Seg)as(keys&nodes&order&pos&cap&Ly&End&_&_&_&Piece).
pose proof(QBD.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold YB in Cell;lia.
+intros p size Zone;pose proof(Yez3 s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold YB in Cell;unfold YV in*;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L&W&End&Diff&Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb6q.
Module Qb6r.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QauY Qab Qb3 Qc5 QcX Qfc QkB Q1f QauG QaAi Qap Qbm Qay Qaa QpR QeY QdS QatM QatV Q4L QatI Qati Qat3.
Lemma YezX {F}(s:state 64 F)hp parts records zones ad k l a:account_list_catalog s hp parts records zones ->records ad ->Yj s ad(Yv8 k)=Word l ->w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YV a 8 p len) ->exists d n cap,YBH s l d hp n cap(Yw9 k)(YiE a(memory s a)).
Proof.
intros Cat Rec Cell Old Away.
destruct(YeAz s(zones ad k)ad(Yv8 k)(Yw9 k)l hp(catalog_lists _ _ _ _ _ Cat ad Rec k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Cat ad k p len Rec Z))as(d&n&cap&Order&Before&Bound& (p&len&P&PL&PH) & (q&size&Q&QL&QH) & (Words&Used&Cap&Width&Span&Rest)).
exists d,n,cap;do 5(split;[assumption|]);intros x Own;change(x=a)in Own;subst x;split;[exact Old|split].
- destruct(Away q size Q);unfold outside_bytes;[left|right];lia.
- intros off In Eq;assert(Small:off<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia).
change(a=(l+n2w off)%w)in Eq;specialize(Away p len P);rewrite Eq in Away;unfold YV in Away;rewrite Yq in Away by(pose proof(w2n_lt d);lia);lia.
Qed.
Theorem YezY {F}kind(s t:state 64 F)hp tab parts records zones ad k l idx rv:YcM s hp tab parts records zones ->records ad ->Yj s ad(Yv8 k)=Word l ->YeAN kind=Yw9 k ->mapped s ->w2n hp<=w2n Yz ->eval s(YeAO kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Y4e kind,s)=(Some(panSem.Return rv),t) ->forall a,w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YV a 8 p len) ->memory t a=memory s a.
Proof.
intros(H&Name&Floor&Bounds&Index&Cat)Rec Slot W M Hi Arg Id V Run a Old Away.
destruct(YezX s hp parts records zones ad k l a Cat Rec Slot Old Away)as(d&n&cap&Layout).
rewrite<- W in Layout;exact(YeAu kind s t l d hp n cap _ idx rv M H Hi Arg Id V Layout Run a eq_refl).
Qed.
Theorem YezZ {F}(s t:state 64 F)hp tab parts records zones ad l idx val rv:YcM s hp tab parts records zones ->records ad ->Yj s ad 24=Word l ->mapped s ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye60,s)=(Some(panSem.Return rv),t) ->forall a,w2n a+8<=w2n hp ->(forall p len,zones ad NonceList p len ->YV a 8 p len) ->memory t a=memory s a.
Proof.
intros(H&Name&Floor&Bounds&Index&Cat)Rec Slot M Hi Local Id V Run a Old Away.
destruct(YezX s hp parts records zones ad NonceList l a Cat Rec Slot Old Away)as(d&n&cap&Layout).
exact(YeBX s t hp l idx val rv d n cap _ M H Hi Local Id V Layout Run a eq_refl).
Qed.
End Qb6r.
Module Qb6s.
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
Import Q0j Qpr QrI QU QXC QQ Qab QcH Qac QN QT QJ Qaf Qaa Qb3 Qaq Qad Qae Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QbP QG Qfc.
Local Abbreviation Yxa:= (Yi guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0j.loc "ad";Const(n2w 0)]))YUG).
Import Qas QY Qb6T Qb6S Qb6b Qb6c Qyc QBG Qb6Z.
Theorem Yeza {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yi guestFn_bal_ensure_account)s ->YCw X s acc out hp segments records zones ->YcM s hp acc segments records zones ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b n,segments b n/\YB b n a) ->evaluate(Yi guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists top more rs zs,YCw X t acc out top more rs zs/\ YcM t top acc more rs zs/\
rs ptr/\Ypc hp segments records zones more rs zs/\Y63 s t segments/\w2n hp<=w2n top.
Proof.
intros M Base Root(origin&rows&R&Inv&AI&Apart)Cat Key Fit QC Run.
destruct(YezA X origin s t hp rows R out acc key ptr Inv AI(path_mapped _ _ _ _ M Root)Key(Yez7 s hp acc segments records zones key Cat QC)Fit Run)as(top&nextrows&Class&Le&Inc&Selected&Ig&Ag).
pose proof(proj2 Inv)as(_&_&_&_&_&H&Al&Limit).
destruct(Yeyw initial s t hp acc segments records zones key ptr M Base Root Cat Al Limit Key QC Fit Run)as(stop&more&rs&zs&AS&Span&Rec&Ext&Agree&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_&_&_&_&_&Ph&_);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists stop,more,rs,zs;split;[exists origin,nextrows,R|];repeat(split;[assumption|]).
exact(YezC X origin s t hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart).
exact Le.
Qed.
End Qb6s.
Module Qb6t.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QBD Qasv QzZ Qasw QG Qb3 Qaq Qab Qasx Qasy Qat7 Qat9 Qoh QatA QatB Qh0 Qdh Qata QatG Qatm Qatn QauX QkB Qfc Qc5 Qbc Qhz.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_&&_)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qb6s QBG Qpr QQe QrI Qas.
Lemma Yezb {F} X(s t:state 64 F)hp tab out parts records zones:Yl t=Yl s ->YCw X s tab out hp parts records zones ->YCw X t tab out hp parts records zones.
Proof.
intros Frame(origin&rows&R&Group&Accounts&Private);exists origin,rows,R.
split;[exact(YpB X origin s t hp rows R out Frame Group)|split;[|exact Private]].
change(Yjp(Yl t)hp tab rows R X);rewrite Frame;exact Accounts.
Qed.
Theorem Yezc {F}(start s t:state 64 F)q hp tab segments records zones key rv X out:let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->YCw X s tab out hp segments records zones ->YcM s hp tab segments records zones ->Ya s(strlit "addr")key ->
(forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->evaluate(root,s)=(Some(panSem.Return rv),t) ->exists caller last ptr stop more rs zs,reached QG.entry_call start q caller/\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
Ya caller(strlit "ad")ptr/\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\rs ptr/\Ypc hp segments records zones more rs zs/\YcM caller stop tab more rs zs/\YCw X caller tab out stop more rs zs.
Proof.
intros root M Base Enter Storage Dir Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs&b&ls&rt&val&mid&last&Args&Look&At&Call&Post&Tail&Exit&Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yi guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:YcM entry hp tab segments records zones)by(exact(Yuc s entry hp tab segments records zones eq_refl Dir)).
destruct(Yeza X start entry mid hp out tab key ptr segments records zones M Base At(Yezb X s entry hp tab out segments records zones eq_refl Storage)D eq_refl Fit Query Call)as(stop&more&rs&zs&NextStorage&After&Member&Progress&Agree&Le).
pose proof NextStorage as(org&rr&regions&G&_).
pose proof(proj2 G)as(_&_&_&_&_&H&Align&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaS|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj(conj Le Hi)(conj Member(conj Progress(conj(Yuc mid caller stop tab more rs zs eq_refl After)(Yezb X mid caller stop tab out more rs zs eq_refl NextStorage)))))).
Qed.
End Qb6t.
Module Qb6u.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbH Qdk QaS Qf4 Qip Qat3 QarS.
Definition Yezd:=map strlit["memcpy";"lst_push";"lst_upsert_idx"].
Definition Yeze:=fold_left Yqn Yezd YMp.
Lemma Yezf {F}kind:@Y7c YER F(Y4e kind).
Proof.
refine(YpQ _ Y82 Yeze _ _ _).
- exact(YoE Yqn(@YsC YER F)
(@YCP YER Y82 F)Yezd YMp YbkA).
- destruct kind;vm_compute;reflexivity.
Qed.
Lemma Yezg {F}:@Y7c YER F Ye60.
Proof.
refine(YpQ _ Y82 Yeze _ _ _).
- exact(YoE Yqn(@YsC YER F)
(@YCP YER Y82 F)Yezd YMp YbkA).
- vm_compute;reflexivity.
Qed.
End Qb6u.
Module Qb6v.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QauY Qab Qb3 Qc5 QdS QcX Qfc.
Definition account_row_pair kind k:=(kind=BalanceRow/\k=BalanceList) \/(kind=CodeRow/\k=CodeList).
Import Qhz.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y4e kind,s)=(Some(panSem.Return rv),t) ->exists l,eval s(YeAO kind)=Some(ValWord l) /\Yj s ptr(Yv8 k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&mid&last&Args&Rest).
change(extra.OPT_MMAP(eval s)[YeAO kind;Const(n2w(YeAN kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(YeAO kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(Yg4 _ _ _ E)as(l& ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YKZ s _ _ l E)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-;exact Cell.
Qed.
Import Qb6q Qb6r Qb6t Qb6u QBG Qpr Qip.
Theorem Yezh {F}kind k(start s t:state 64 F)hp tab segments records zones key idx rv X out:account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi(YeAM kind))s ->YCw X s tab out hp segments records zones ->YcM s hp tab segments records zones ->Ya s(strlit "addr")key ->
(forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yi(YeAM kind),s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yz/\Ypc hp segments records zones more rs zs/\YcM t stop tab more rs zs/\YCw X t tab out stop more rs zs.
Proof.
intros Pair M Base At Storage Dir Key Query Fit I V Run.
assert(Body:Yi(YeAM kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y4e kind))by(destruct Pair as[(-> &_)|(-> &_)];reflexivity).
rewrite Body in At,Run.
destruct(Yezc start s t(Y4e kind)hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l&Arg&Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> &_)|(-> &_)].
- destruct V as(w&Val&Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c&len&C&L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(YeBe kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop&more&fresh&Room&Second&End).
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(Yezf kind caller last _ Ms(ex_intro _ mid(conj(proj1 Next)Align))Tail Logic.I)as(h&PH&AH).
assert(P:Yo last stop)by exact(proj1 End);unfold Yo in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(YezW X caller last mid stop tab out seg rs zs more rs fresh ptr k SLayout Next End Second AH Room Dom Byte Member(YezY kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)Ms(proj2 Grow)Arg Id Values Tail))as After.
exists stop,more,rs,fresh;split;[lia|split;[eapply YeBP;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(Yuc last t stop tab more rs fresh Exit End)|exact(Yezb X last t stop tab out more rs fresh Exit After)].
Qed.
End Qb6v.
Module Qb6w.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QauY Qab Qb3 Qc5 QdS QcX Qfc Qbc QarS QaN Qhz Qb6q Qb6r Qb6t Qb6u QBG Qpr Qip.
Theorem Yezi {F}(start s t:state 64 F)hp tab segments records zones key idx val rv X out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_add_nonce_change)s ->YCw X s tab out hp segments records zones ->YcM s hp tab segments records zones ->Ya s(strlit "addr")key ->
(forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yi guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yz/\Ypc hp segments records zones more rs zs/\YcM t stop tab more rs zs/\YCw X t tab out stop more rs zs.
Proof.
intros M Base At Storage Dir Key Query Fit I V Run.
destruct(Yezc start s t _ hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&Read&Rest& ->);destruct(Yg4 _ _ _ Read)as(l& ->).
destruct(YKZ caller _ _ l Read)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in*end.
assert(Same:Yl scan=Yl caller)by reflexivity.
assert(D:YcM scan mid tab seg rs zs)by(exact(Yuc caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx/\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(YeBf scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest)as(stop&more&fresh&Room&Second&End).
pose proof(Yezb X caller scan mid tab out seg rs zs Same SLayout)as Ss.
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(Yezg scan u _ Ms(ex_intro _ mid(conj(proj1 D)Align))Rest Logic.I)as(h&PH&AH).
assert(P:Yo u stop)by exact(proj1 End);unfold Yo in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
pose proof(YezW X scan u mid stop tab out seg rs zs more rs fresh ptr NonceList Ss D End Second AH Room Dom Byte Member(YezZ scan u mid tab seg rs zs ptr l idx val rv D Member Cell Ms(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest))as After.
assert(Frame:Yl t=Yl u)by(rewrite Exit;reflexivity).
exists stop,more,rs,fresh;split;[lia|split;[eapply YeBP;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(Yuc u t stop tab more rs fresh Frame End)|exact(Yezb X u t stop tab out more rs fresh Frame After)].
Qed.
End Qb6w.
Module Qb6x.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QauY Qab Qb3 Qc5 QcX Qfc QkB Q1f QauG QaAi Qap Qbm Qay Qaa QpR QdS QauZ QuP QGA QYq Qac QatB Qb6m Qb6n QOG Qb6o QBG Qyc QpA QrI Qpr QQe Qas Q4L QaP Qaua.
Theorem Yezj {F} X(origin s t:state 64 F)hp dir registry R out parts records zones k key idx rv:Ye7 X origin s hp registry R out ->Yjp s hp dir registry R X ->Yk7 registry R records zones ->(forall rec r,registry rec r ->records rec) ->mapped s ->YcM s hp dir parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yv8 k)) ->Ya s(strlit "esz")(n2w(Yw9 k)) ->Ya s(strlit "idx")idx ->evaluate(Yi guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->YcM t hp dir parts records zones/\YCw X t dir out hp parts records zones.
Proof.
intros Group(Name&Base&Accounts)Private Back M Dir Key Off Width Id Run.
pose proof(YeEj s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run)as Final.
split;[exact Final|].
destruct(YJ6 s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj2 Group)as(_&_&_&_&_&H&Al&Lim).
refine(YezU X X origin s t hp hp registry R out dir ks ns ord half parts records zones Group Private Name Base AT(proj1 Final)Al ltac:(lia)Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _(proj1(proj2(proj1 Group)))_).
- intros b len a Phys Cell;apply(YezT s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
assert(Seg:YV p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Private b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- exact(proj2(Private b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad k p size(Back rec r Member)Rec Zone)as A.
unfold YV in*;lia. }
unfold YB in Cell;unfold YV in*;lia.
- intros b len a Seg Cell;apply(YezT s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
pose proof(Yez3 s hp dir _ _ ks ns ord half parts records zones b len ad k p size AT Seg Dir Rec Zone)as Away.
unfold YB in Cell;unfold YV in*;lia.
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb6x.
Module Qb6y.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QauY Qab Qb3 Qc5 QcX Qfc QkB Q1f QauG QaAi Qap Qbm Qay Qaa QpR QdS QauZ QuP QGA QYq Qac QatB Qb6m Qb6n QOG Qb6o QBG Qyc QpA QrI Qpr QQe Qas Q4L QaP Qaua Qb6x Qb6p.
Theorem Yezk {F} X(s t:state 64 F)hp dir out parts records zones k key idx rv:YCw X s dir out hp parts records zones ->mapped s ->YcM s hp dir parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yv8 k)) ->Ya s(strlit "esz")(n2w(Yw9 k)) ->Ya s(strlit "idx")idx ->evaluate(Yi guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->YcM t hp dir parts records zones/\YCw X t dir out hp parts records zones.
Proof.
intros(origin&rows&R&Group&Accounts&Private)M Dir K O W I Run.
destruct(YezV X origin s hp dir rows R out parts records zones Group Accounts Private Dir)as(G&A&P).
exact(Yezj X origin s t hp dir(fun rec r=>rows rec r/\records rec)R out parts records zones k key idx rv G A P(fun rec r E=>proj2 E)M Dir K O W I Run).
Qed.
End Qb6y.
Module Qb6z.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QSe QJ Qbm Qac.
Import alignment.
Import Parameters.
Import QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QSu QWf.
Import QarN QuP Qlh QA6 QYs Qaa QsL QeE Qag.
Local Opaque guestAst.
Import QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QauY Qab Qb3 Qc5 QdS QcX Qfc Qaua Qaub Qauc Qhz Qaue Qaf QbN Qasd QauQ Qb6v Qb6w Qb6y QBG Qpr.
Theorem Yezl {F}(start before s t:state 64 F)cmd hp tab segments records zones rv X out:List.In cmd Y0N ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm before ->reached Ybm before cmd s ->YCw X s tab out hp segments records zones ->YcM s hp tab segments records zones ->
(forall key,Ya s(strlit "addr")key ->(forall a,Ycz key 20 a ->exists b len,segments b len/\YB b len a) /\w2n key+20<=dimword 64) ->evaluate(cmd,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yz/\Ypc hp segments records zones more rs zs/\YcM t stop tab more rs zs/\YCw X t tab out stop more rs zs.
Proof.
intros Choices M Base Start At Storage Dir Query Run.
pose proof(YP _ _(proj1 M)_ _ Start)as C;pose proof(Yn _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEq before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(Yezh BalanceRow BalanceList start s t hp tab segments records zones key idx rv X out(or_introl(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeEr before s C At)as(key&idx&v&K&I&V);destruct(Query key K)as(Q&Fit).
exact(Yezi start s t hp tab segments records zones key idx v rv X out M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeEs before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(Yezh CodeRow CodeList start s t hp tab segments records zones key idx rv X out(or_intror(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeEt before s C At)as(key&idx&K&I).
destruct(YeEU before s C At)as(off&width&Shape&O&W).
pose proof Storage as(org&rr&reg&Group&_);pose proof(proj2 Group)as(_&_&_&_&_&H&Al&High).
exists hp,segments,records,zones;split;[lia|split;[apply Y26|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(Yezk X s t hp tab out segments records zones BalanceList key idx rv)|apply(Yezk X s t hp tab out segments records zones NonceList key idx rv)|apply(Yezk X s t hp tab out segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qb6z.
Module Qb70.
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
Import Qayr QC7 QaW Qa9 QaH Qez Qar Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr QauU QgV QbP Qayu Qag Qib Qd8 QtL Qayy QaA QkS QeJ QjH QBG Qb6l Qb6z QaQ Qbq Qbh QaR Qayw.
Theorem Yezm {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->forall spec,List.In spec tx_rows ->forall h r,Yo u h ->Ybd u h r ->Yj u tx(record_offset spec)=Word(Yx r) ->forall top q,Yo z top ->Ybd z top q ->Yj z tx(record_offset spec)=Word(Yx q) ->q=r.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb6 20(YZ r)key/\ Ybd u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeay x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
intros spec Member h r Ph R Slot top q Pt Q SlotT.
destruct(Ybn u tx _ _ spec T Member)as(xs&row&ys&Eq&Bind&W&Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ident:r=row)by(apply(Ya8 u h hp r row R(proj1(proj1 G row InR)));pose proof(proj2 Bind)as Fd;change(Yj u tx(record_offset spec)=Word(Yx row))in Fd;congruence).
subst row.
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeb2 start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(YebB u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YkI u z hp stop _ _ G(proj1 Grow)Dom Byte(fun item base size a I S=>Keep base size a(Sep item I base size S)))as Final.
apply(Ya8 z top stop q r Q(proj1(proj1 Final r InR))).
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in Member;repeat destruct Member as[<-|Member];cbn;try lia;contradiction).
assert(Fd:Yj z tx(record_offset spec)=Yj u tx(record_offset spec)).
{ unfold Yj;apply(Keep tx 72);[exact(proj1(proj2 Regions))|].
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
congruence.
Qed.
End Qb70.
Module Qb71.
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
Theorem Yezn {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in(exists holder tab key,YDU s transaction_code holder tab key) ->mapped s ->Y7 s bs tx msg fence first owns ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YnH s t tx/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros base owns Entry M Tables Run.
pose proof(Yqh s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct Entry as(holder&tab&key&Owner&_&Field&T&K&V).
change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord holder))in Owner;rewrite Ts in Owner;injection Owner as<-.
set(spec:=Build_record_table 40 52 56 8).
assert(InSpec:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn s tx _ _ spec Fresh InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
change(Yj s tx 40=Word tab)in Field;change(Yj s tx 40=Word(Yx q))in Slot;rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Ykr s t hp q key(n2w 1)rv Ready H Max M T K V Run b len a L W Hi(proj1(Yfk _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybn s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yj s tx 16=Word(Yx r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
pose proof(Yeob s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp spec peer q r R H InSpec InP ltac:(discriminate)Slot Ready Other Good)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YZ r(Yx r)88)by(left;auto).
destruct(Ycw s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yj;eapply(Ykr s t hp q key(n2w 1)rv Ready H Max M T K V Run(Yx r)88 _ Low Len Hi(proj1(Yfk _ _)Apart _ _ Seg)).
unfold YB;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb71.
Module Qb72.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Theorem Yezo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yak bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros base owns key M Sk(Before&After)Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(YebE u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B);intros a _;now rewrite Mem. }
destruct(YeDX s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YebE s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ylk u mid 40 "k" tx(Yx q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrG u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yx q)).
{ change(Yj(Yl en)tx 40=Word(Yx q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,Ycz key(record_key_size spec)a ->exists b len,Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YB;rewrite(YnA key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(YerB en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yx q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val Ev)as Done.
pose proof(YrG fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Qb72.
Module Qb73.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6.
Theorem Yezp {F}(s t:state 64 F)hp tx key r rv:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 40(Yx r) ->Ybd s hp r ->
(forall b n,YZ r b n ->YV key 52 b n) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
(exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
forall b n a,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YV b n key 52 ->
(forall c k,YZ r c k ->YV b n c k) ->YB b n a ->memory t a=memory s a.
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain&Slot)Ready Sep Run.
destruct(YeDX s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- pose proof(f_equal snd Same:globals t=globals s)as Gl;split;[exists hp;split;[unfold Yo;now rewrite Gl|auto with*]|split;[now rewrite Gl|]];intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yan u tx 40(Yx r)).
{ split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Ylk u mid 40 "k" tx(Yx r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)as(en&fin&ret&Tab&Key&Val&Entry&Ev&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(P:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;change(Yo u hp);unfold Yo;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Row:Ybd en hp r).
{ destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YlA s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YB in Cell;unfold YV in Sep;lia. }
pose proof(f_equal snd Final:globals t=globals mid)as GT.
pose proof(f_equal(@globals 64 F)Exit:globals mid=globals fin)as GM.
pose proof(f_equal(@globals 64 F)Entry:globals en=globals u)as GE.
destruct(YGG(w2n hp)en fin _ Me(ex_intro _ hp(conj P(conj(N.le_refl _)Hi)))Ev Logic.I)as(top&Pt&Span).
destruct(YYQ en fin _ Me(ex_intro _ hp(conj P Al))Ev Logic.I)as(h&Ph&Ah).
rewrite Pt in Ph;injection Ph as<-.
split;[exists top;split;[unfold Yo;now rewrite GT,GM|auto]|split].
+rewrite GT,GM;transitivity(FLOOKUP(globals en)(strlit "bal_accounts"));[exact(Yar _ _(proj1 accounts_key_preserved)(Yi guestFn_htab_set,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Ev)|now rewrite GE,G].
+intros b n a Low Width End Away Apart Cell;rewrite E,Z.
transitivity(memory en a);[|rewrite A;apply Write;unfold YB in Cell;unfold YV in Away;lia].
apply(Ykr en fin hp r key(n2w 1)ret Row P Hi Me Tab Key Val Ev b n a Low Width End);[|exact Cell].
apply(proj1(Yfk(fun c k=>c=b/\k=n)r));[intros c k x len[-> ->]In;exact(Apart x len In)|auto].
Qed.
End Qb73.
Module Qb74.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiN Qpr QrI QpA QQe QXC Qkm Qaxm Qae Qiv Qfp Qad Qaq QaP Qas Qzn Qyc QBG QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qb6o Qay6 QdW Qjs Qdh QaI QQ Qb6l QeJ QjH.
Definition Yezq {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=YePI rows R(fun _ _=>False)dir ks ns ord half b len \/Yen s hp dir parts records zones b len.
End Qb74.
Module Qb75.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiN Qpr QrI QpA QQe QXC Qkm Qaxm Qae Qiv Qfp Qad Qaq QaP Qas Qzn Qyc QBG QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qb6o Qay6 QdW Qjs Qdh QaI QQ Qb6l QeJ QjH Qb74 QOG Qcp.
Lemma Yezr {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out:Ye7 X origin s hp rows R out ->accounts_at s hp dir(Yu6 rows R X)(YF2 rows)ks ns ord half ->YcM s hp dir parts records zones ->forall b len,Yezq s hp dir rows R ks ns ord half parts records zones b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros Group AT Dir b len[[Region|Table]|Piece];[| |exact(Ynk s hp dir parts records zones Dir b len Piece)].
- destruct Region as[L|[[]|(rec&r&Member&Seg)]];[exact(proj1(proj2 Group)b len L)|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_&_& (_&Ready&_) &_&Low&End).
destruct Seg as[S|(-> & ->)];[exact(YB0 s hp r b len Ready S)|lia].
- destruct(YV5 s hp dir _ _ ks ns ord half b len AT Table)as(ks' &ns' &ord' &pos&cap&Ly&End&Min&_&_&Seg).
pose proof(QBD.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
destruct Dir as(_&_&Floor&_);destruct Ly as((Tn&No&_) &Tk&Kn&_);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yezs {F} X(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:let keep:=Yezq s hp dir rows R ks ns ord half parts records zones in
Ye7 X origin s hp rows R out ->Yk7 rows R records zones ->YcM s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->accounts_at s hp dir(Yu6 rows R X)(YF2 rows)ks ns ord half ->
(exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->Yb9 keep s t ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YdP t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw X t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top&H&Al&Span)Keep Dom Byte Name Tables.
assert(Done:YcM t top dir parts records zones).
{ refine(Yps s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(YezR t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns X out top parts records zones Tables Done).
refine(YezU X X origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(proj1(proj2(proj1 Inv))b len P)as(L&W&End&Diff&Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb75.
Module Qb76.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiN Qpr QrI QpA QQe QXC Qkm Qaxm Qae Qiv Qfp Qad Qaq QaP Qas Qzn Qyc QBG QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qb6o Qay6 QdW Qjs Qdh QaI QQ Qb6l QeJ QjH Qb74 QOG Qcp Qep QC8.
Lemma Y4y {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out p size:Ye7 X origin s hp rows R out ->accounts_at s hp dir(Yu6 rows R X)(YF2 rows)ks ns ord half ->YcM s hp dir parts records zones ->X p size ->Ycx parts records zones p size ->forall b len,Yezq s hp dir rows R ks ns ord half parts records zones b len ->YV b len p size.
Proof.
intros Group AT Dir Xp(Cover&Rec&Zones)b len[[Region|Table]|Piece].
- destruct(proj1(proj2(proj1 Group))p size Xp)as(_&_&_&Lists&Rows).
destruct Region as[L|[[]|(ad&r&Member&Seg)]].
+destruct(Lists b len L);unfold YV;auto.
+destruct(Rows ad r Member)as(S&A);destruct Seg as[T|(-> & ->)];[specialize(S b len T)|];unfold YV in*;tauto.
- exact(YJm s hp dir _ _ _ b len p size(Y2G _ _ _ _ _ ks ns ord half AT)
(YV5 s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Xp))).
- exact(YCc s hp dir parts records zones p size(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rec Zones b len Piece).
Qed.
End Qb76.
Module Qb77.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiN Qpr QrI QpA QQe QXC Qkm Qaxm Qae Qiv Qfp Qad Qaq QaP Qas Qzn Qyc QBG QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qb6o Qay6 QdW Qjs Qdh QaI QQ Qb6l QeJ QjH Qb74 QOG Qcp Qb75.
Definition Yezt(hp top:word 64)(X Y:word 64->N->Prop):=forall b len,Y b len ->X b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n top).
Theorem Yezu {F} X(Y:word 64->N->Prop)(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:let keep:=Yezq s hp dir rows R ks ns ord half parts records zones in
Ye7 X origin s hp rows R out ->Yk7 rows R records zones ->YcM s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->accounts_at s hp dir(Yu6 rows R X)(YF2 rows)ks ns ord half ->
(exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->Yb9 keep s t ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall top,Yo t top ->Yezt hp top X Y) ->YdP t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw Y t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top&H&Al&Span)Keep Dom Byte Name Tables Ext.
assert(Growth:forall b len,Y b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n top/\(X b len \/w2n hp<=w2n b)).
{ intros b len S;destruct(Ext top H b len S)as[Old|(Fresh&L&W&E)];[|exact(conj L(conj W(conj E(or_intror Fresh))))].
destruct(proj1(proj2(proj1 Inv))b len Old)as(L&W&E&_);split;[exact L|split;[exact W|split;[lia|now left]]]. }
assert(Done:YcM t top dir parts records zones).
{ refine(Yps s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(YezR t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y out top parts records zones Tables Done).
refine(YezU X Y origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(Growth b len P)as(L&W&End&Case);split;[exact L|split;[exact W|split;[exact End|]]];destruct Case as[Old|Fresh];cycle 1.
+split.
*intros c k Slice;pose proof(Yezr X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl(or_introl Slice))));unfold YV;lia.
*intros rec r Row;split.
-- intros c k Seg;assert(V:Yu6 rows R(fun _ _=>False)c k)by(right;right;exists rec,r;auto).
pose proof(Yezr X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl V)));unfold YV;lia.
-- assert(V:Yu6 rows R(fun _ _=>False)rec 24)by(right;right;exists rec,r;auto).
pose proof(Yezr X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir rec 24(or_introl(or_introl V)));unfold YV;lia.
+exact(proj2(proj2(proj2(proj1(proj2(proj1 Inv))b len Old)))).
- apply Y8G;intros b len[Slice|[Yb|Row]]c k Seg;pose proof(YeNr s hp dir _ _ ks ns ord half Base AT c k Seg)as(L&W&E&Sep).
+exact(Sep b len(or_introl Slice)).
+destruct(Growth b len Yb)as(_&_&_& [Old|New]);[exact(Sep b len(or_intror(or_introl Old)))|unfold YV;lia].
+exact(Sep b len(or_intror(or_intror Row))).
Qed.
End Qb77.
Module Qb78.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb5Z Qb9 Qcj Qatq Qa3.
Theorem Yezv {F}(s t:state 64 F)hp top tx key r q rv owns:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 40(Yx r) ->YaB s hp r ->YaB t top q ->Yx q=Yx r ->Yaw owns r ->(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall a,Ycz key(Yau r)a ->exists b n,owns b n/\YB b n a) ->w2n key+Yau r<=dimword 64 ->(forall b n,YZ r b n ->YV key 52 b n) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain&Slot)Ready FinalReady Same Away Bounds Query KeyFit Sep Run.
destruct(YeDX s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- left;apply(Ya8 s top hp q r);[|exact(YaQ _ _ _ Ready)|exact Same].
apply YaQ;exact(YewL t s(eq_sym(f_equal fst Data))(eq_sym Dom)(eq_sym Byte)top q FinalReady).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yan u tx 40(Yx r)).
{ split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Ylk u mid 40 "k" tx(Yx r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)as(en&fin&ret&Tab&Key&Val&Entry&Ev&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(P:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;change(Yo u hp);unfold Yo;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
assert(R:YaB en hp r).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YB in Cell;unfold YV in Sep;lia. }
assert(Q:YaB fin top q).
{ change(YaB(Yl fin)top q);rewrite<-Exit;change(YaB mid top q).
exact(YewL t mid(eq_sym(f_equal fst Final))(eq_sym Dom)(eq_sym Byte)top q FinalReady). }
exact(YeBq en fin hp top r q owns key(n2w 1)ret R Q Same Away Bounds Query KeyFit P Al Hi Me Tab Key Val Ev).
Qed.
End Qb78.
Module Qb79.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb76 Qb74 QjH QBG QpA QrI Qpr Qep Qb77.
Theorem Yezw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop)out:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yak bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yo s hp ->Ybd s hp r ->Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X s dir out) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,Yo s hp ->Yo t top ->Yezt hp top X Y) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw Y t dir out).
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Run Ext.
pose proof(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Plain.
pose proof(Yezo s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Sk Order Early Plain Run)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YZ q p size ->YV key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QgJ.active_key_region)S)as Ap.
unfold YV in*;lia. }
destruct(Yezp s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Accounts as(_&Base&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
refine(Yezu X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Base M AT Top _ Dom Byte KeptName Next(fun top T=>Ext hp top H T)).
intros p len a Phys Cell;destruct(Yezr X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones out key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qb79.
Module Qb7A.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb76 Qb74 QjH QBG QpA QrI Qpr Qep Qb77 Qdi Qb78 Qb9 QZE Qa3 Qcj Qb79.
Definition YgY {F}(s t:state 64 F)(X:word 64->N->Prop)b len:=X b len \/(88<=w2n b/\24<=len/\(forall hp,Yo s hp ->w2n hp<=w2n b) /\forall top,Yo t top ->w2n b+len<=w2n top).
Lemma Yezx {F}(s t:state 64 F)hp top X:Yo s hp ->Yo t top ->Yezt hp top X(YgY s t X).
Proof. intros H T b len[Old|(L&W&From&End)];[now left|right;exact(conj(From hp H)(conj L(conj W(End top T))))]. Qed.
Lemma Yezy {F}(s t:state 64 F)hp top X r q:Yo s hp ->Yo t top ->YaB t top q ->Yx q=Yx r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->(forall b len,YZ r b len ->X b len) ->forall b len,YZ q b len ->YgY s t X b len.
Proof.
intros H T(Base&W&Wide&Live)Addr[->|Low]Cover b len Seg;[left;now apply Cover|].
pose proof(Yhi _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
destruct Live as(Min' &Ak&An&Ao&E&Shape).
assert(L:exists pos,YdI t(Yx q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yau q)(table_stride q)(YcX(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
assert(Header:b=Yx q/\len=88 \/w2n hp<=w2n b).
{ destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[left;apply Cover;left;auto|right].
split;[exact Lb|split;[exact Min|split]];intros p P;unfold Yo in H,T,P;[rewrite H in P|rewrite T in P];injection P as<-;assumption.
Qed.
Theorem Yezz {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in let Y:=YgY s t X in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yak bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yo s hp ->Ybd s hp r ->Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X s dir out) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw Y t dir out) /\
forall top q,Yo t top ->Ybd t top q ->Yj t tx 40=Word(Yx q) ->forall b len,YZ q b len ->Y b len.
Proof.
intros owns key Y M Sk Order Early Xkey Cover Initial Run.
pose proof(Yezw s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y out M Sk Order Early Xkey Cover Initial Run(fun hp top=>Yezx s t hp top X))as Next.
split;[exact Next|].
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Rest).
destruct Next as(RuntimeT&h&ps&rs&zs&os&fs&index&PH&Dt&Bt&Tt&Gt&StrongT&RestT).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn s tx _ _ spec T Member)as(xs&r&ys&Eq&Slot&W&Str).
destruct(Ybn t tx _ _ spec Tt Member)as(xst&final&yst&Eqt&SlotT&Wt&Strt).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(InT:List.In final(os++fs))by(apply in_or_app;right;rewrite Eqt;apply in_elt).
assert(R:YaB s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(Rt:YaB t h final)by(apply StrongT;[exact InT|right;exists 40;split;[cbn;tauto|exact(proj2 SlotT)]]).
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Row:=YaQ s hp r R).
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,YZ r p size ->YV key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QgJ.active_key_region)S)as Ap.
unfold YV in*;lia. }
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
destruct(Yezp s t hp tx key r rv M H A Max Sk ltac:(lia)Fit Ts Slot Row Safe Run)as(_&_&Keep).
assert(WordFrame:Yj t tx 40=Yj s tx 40).
{ unfold Yj;apply(Keep tx 72).
- pose proof(Bounds tx 72(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))));lia.
- lia.
- lia.
- unfold YV;lia.
- intros p len Seg;exact(Apart tx 72 p len(or_intror(conj eq_refl eq_refl))Seg).
- unfold YB;rewrite Yq by lia;lia. }
assert(Adr:Yx final=Yx r)by(pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yj s tx 40=Word(Yx r))in S0;change(Yj t tx 40=Word(Yx final))in S1;congruence).
set(regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Query:forall a,Ycz key(Yau r)a ->exists b n,regular b n/\YB b n a).
{ intros a(j&J& ->);change(Yau r=52)in W;rewrite W in J;exists key,64;split;[apply QgJ.active_key_region|].
unfold YB;rewrite(YnA key 52 j ltac:(lia)J).
assert(Al:aligned 3 key)by(apply aligned_align);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
assert(KeyFit:w2n key+Yau r<=dimword 64)by(change(Yau r=52)in W;rewrite W;lia).
pose proof(Yezv s t hp h tx key r final rv regular M H A Max Sk ltac:(lia)Fit Ts Slot R Rt Adr Apart(fun b len O=>Bounds b len(or_introl(or_introl O)))Query KeyFit Safe Run)as Origin.
intros top q Qt QR QS.
assert(Id:q=final)by(apply(Ya8 t top h q final QR(YaQ t h final Rt));pose proof(proj2 SlotT)as Fd;change(Yj t tx 40=Word(Yx final))in Fd;congruence).
subst q;exact(Yezy s t hp h X r final H PH Rt Adr Origin(Cover hp r H Row(proj2 Slot))).
Qed.
End Qb7A.
Module Qb7B.
Import Base Classical.
Import words.
Import panSem.
Import Qay9 QeJ QjH QBG Qae QaP Qaq QIk QaI Qbh Qfh Qa3 Qas Qb9.
Open Scope N_scope.
Definition Yf00 {F}(s:state 64 F)(dir buf packet b:word 64)(n:N):=88<=w2n b/\24<=n/\(forall hp,Yo s hp ->w2n b+n<=w2n hp) /\
YV b n packet 96/\(w2n b+n<=w2n dir \/w2n buf<=w2n b).
Lemma Yf01 {F}(s:state 64 F)hp dir buf packet r b n:Yo s hp ->Ybd s hp r ->w2n buf<=w2n(Yx r) ->YZ r b n ->YV b n packet 96 ->Yf00 s dir buf packet b n.
Proof.
intros H Ready Low Piece Away;pose proof(Ypx s hp r b n Ready Piece)as Floor.
destruct Ready as(Base&Width&Wide&Live);pose proof(Ycw s hp _ _ _ _ Live Base Wide b n Piece)as(L&Size&End).
assert(High:w2n buf<=w2n b)by lia;unfold Yf00;refine(conj L(conj Size(conj _(conj Away(or_intror High))))).
intros top P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact End.
Qed.
Lemma Yf02 {F}(s:state 64 F)dir buf packet floor scratch:112<=floor ->floor<=w2n dir ->floor<=w2n packet ->88<=w2n scratch ->w2n scratch+52<=floor ->88<=w2n buf ->w2n buf+64<=w2n packet ->
(forall hp,Yo s hp ->w2n packet<=w2n hp) ->let X:=Yf00 s dir buf packet in
X(n2w 88)(floor-88) /\X scratch 52/\X buf 64.
Proof.
intros Low Dir End Slo Shi Blo Bhi Fits X.
assert(Before:forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
(w2n b+n<=w2n dir \/w2n buf<=w2n b) ->X b n).
{ intros b n L Size Bound Side;refine(conj L(conj Size(conj _(conj(or_introl Bound)Side)))).
intros hp H;specialize(Fits hp H);lia. }
split;[|split];apply Before;change(w2n(n2w 88:word 64))with 88;try lia;try(left;lia);right;lia.
Qed.
End Qb7B.
Module Qb7C.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem.
Import Qay9 Qay7 Qay8 Qb7B QBG QjH QeJ Qdh Qep Qyc QaP Qaq QBN QOG QC8 QpA QiN QzZ Qae QQe Qas QbQ Qoh Qad Qpr Qaxj.
Open Scope N_scope.
Definition Yf03 {F}(s:state 64 F)hp dir b n:=exists P vals,Y0T s hp dir P vals/\YwU P b n.
Theorem Yf04 {F}(s:state 64 F)prior(X:word 64->N->Prop)buf lo slabfloor packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes:96<=bytes ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YePM prior buf lo slabfloor s ->88<=w2n packet ->w2n slabfloor<=w2n packet ->
(forall hp,Yo s hp ->w2n packet+96<=w2n hp) ->
(forall hp,Yo s hp ->forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\YV b n packet 96/\
((w2n b+n<=w2n lo \/w2n slabfloor<=w2n b) \/Yf03 s hp dir b n)) ->YdP s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw X s dir packet).
Proof.
intros Width(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H1&I&J&K&L&M&N1&O&P&Q&Heat&IX).
intros(heap&acc&ks&ns&ord&half&ix&H&Al&FH&Lim&XB&GA&Base&AT&ASpan&GI&W&Ready&ISpan&Sep)Low Next Room Cover.
assert(Inv:Ye7 X s s heap YZm(YePJ packet)packet).
{ apply(YePL X s heap packet H Al Lim Low(Room heap H)).
intros b n Xb;destruct(Cover heap H b n Xb)as(LowB&Wide&EndB&Disj&_);auto. }
assert(Same:hp=heap)by(unfold Yo in A,H;rewrite H in A;now injection A). subst hp.
pose proof(proj1(proj2 B))as Dir.
assert(DA:dir=acc)by(rewrite GA in Dir;now injection Dir). subst dir.
split;[exact Runtime|exists heap,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]). split;[split;[exact Heat|]|exact IX].
exists s,YZm,(YePJ packet);split;[exact Inv|split].
- split;[exact GA|split;[exact Base|]].
apply(Y2G _ _ _ _ _ ks ns ord half).
apply(Y9e s s heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |intros v V;exact V].
apply Y8G;intros b n Owned c k Seg;destruct(ASpan c k Seg)as(LeftBound&U).
destruct Owned as[(-> & ->)|[Xb|(rec&r& [] &_)]].
+unfold YV;lia.
+destruct(Cover heap H b n Xb)as(_&_&_&_& [[Old|New]|Physical]);try(unfold YV;lia).
destruct Physical as(P0&vals&Account&base&size&Part&LB&UB).
pose proof(YJm s heap acc P0 vals _ c k base size Account(YV5 s heap acc _ _ ks ns ord half c k AT Seg)Part)as Away;unfold YV in*;lia.
- intros c k[(-> & ->)|(p&r& [] &_)].
destruct Heat as((_&RA&ZA) &Warm).
split.
+intros ad R. specialize(RA ad R). unfold YV in*;lia.
+intros b len(ad&j&R&Z). specialize(ZA ad j b len R Z). unfold YV in*;lia.
Qed.
End Qb7C.
Module Q8G.
Import Base Classical.
Import words.
Import panSem.
Import Qb7C Qb7B Qay9 QeJ QjH QBG Qdh QaI Qbh QaQ QaR QbQ QaW Qa9 Qbq Qb9 Qae QaP Qaq Qfh Qa3 Qas QaH Qef QY QU Qad QzZ Qoh QC8.
Open Scope N_scope.
Definition YZu {F}(s:state 64 F)dir buf packet b len:=Yf00 s dir buf packet b len \/
(88<=w2n b/\24<=len/\YV b len packet 96/\
forall hp,Yo s hp ->w2n b+len<=w2n hp/\Yf03 s hp dir b len).
Lemma Yf05 {F}(s:state 64 F)prior buf dir packet bs pl rows count bo arr tx log cell floor msg fence first owns bytes:96<=bytes ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YePM prior buf dir buf s ->88<=w2n packet ->w2n buf<=w2n packet ->(forall hp,Yo s hp ->w2n packet+96<=w2n hp) ->YdP s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw(YZu s dir buf packet)s dir packet).
Proof.
intros W T S L G Fit;apply(Yf04 s prior _ buf dir buf packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes W T S L G Fit).
intros hp H b n[(Base&Size&End&Apart&Slab)|(Base&Size&Apart&Ready)].
- exact(conj Base(conj Size(conj(End hp H)(conj Apart(or_introl Slab))))).
- destruct(Ready hp H)as(End&P);exact(conj Base(conj Size(conj End(conj Apart(or_intror P))))).
Qed.
Import finite_map.
Import Qbd Qbs QbP Qcj.
Theorem Yf06 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec(block:bool):registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->owns packet bytes ->96<=bytes ->List.In spec(if block then block_rows++[YaF]else tx_rows) ->Yo s hp ->Ybd s hp row ->Yj s(if block then bs else tx)(record_offset spec)=Word(Yx row) ->forall b len,YZ row b len ->YZu s dir buf packet b len.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ix&H&Directory&B&T&Group&Strong&Sep&Rest)P Width Member Hp Ready Field b len Piece.
assert(Find:exists q,List.In q(old++fresh) /\Yj s(if block then bs else tx)(record_offset spec)=Word(Yx q)).
{ destruct block;cbn in Member|- *;[destruct(Ybn s bs _ _ spec B Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybn s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q&InQ&Fd).
assert(Q:row=q)by(apply(Ya8 s hp h row q Ready(proj1(proj1 Group q InQ)));congruence).
subst q;destruct(Sep row InQ b len Piece)as(Cover&_).
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
assert(Find:exists q,List.In q(old0++fresh0) /\Yj s(if block then bs else tx)(record_offset spec)=Word(Yx q)).
{ destruct block;cbn in Member|- *;[destruct(Ybn s bs _ _ spec Bl Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybn s tx _ _ spec Tr Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q&I0&Field0);assert(I:List.In q((old0++fresh0)++warm))by(apply in_or_app;now left).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(Q:row=q)by(apply(Ya8 s hp heap row q Ready Rq);congruence).
subst q;specialize(Aq packet bytes b len P Piece).
destruct Ready as(Base&Width0&Wide&Live);destruct(Ycw s hp _ _ _ _ Live Base Wide b len Piece)as(L&Size&End).
right;refine(conj L(conj Size(conj _ _)));[unfold YV in*;lia|].
intros top At;unfold Yo in At,H,Hp;rewrite Hp in At,H;injection At as<-;injection H as<-.
split;[exact End|]. destruct Directory as(_&_&_&_&Index&_).
exists parts,(Ye5U s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.
Theorem Yf07 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->owns packet bytes ->96<=bytes ->List.In spec tx_rows ->Yo s hp ->Ybd s hp row ->Yj s tx(record_offset spec)=Word(Yx row) ->forall b len,YZ row b len ->YZu s dir buf packet b len.
Proof. exact(Yf06 s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec false). Qed.
Theorem Yf08 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->96<=bytes ->Yo s hp ->Ybd s hp row ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx row)) ->forall b len,YZ row b len ->YZu s dir buf packet b len.
Proof.
intros(_&h&parts&records&zones&old&fresh&ix&H&Directory&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX)Wide Hp R Field b len Piece.
pose proof(YaQ s h ix Ready)as Ri.
assert(E:row=ix)by(apply(Ya8 s hp h row ix R Ri);rewrite Field in Name;now injection Name).
subst ix;destruct(SI b len Piece)as(Cover&_);pose proof(IX b len Piece)as Away.
destruct R as(Base&W&Stride&Live);destruct(Ycw s hp _ _ _ _ Live Base Stride b len Piece)as(L&Size&End).
right;refine(conj L(conj Size(conj _ _)));[unfold YV in*;lia|].
intros top At;unfold Yo in At,H,Hp;rewrite Hp in At,H;injection At as<-;injection H as<-.
split;[exact End|]. destruct Directory as(_&_&_&_&Index&_).
exists parts,(Ye5U s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.
End Q8G.
Module Qb7D.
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
Import Qayr QC7 QaW Qa9 QaH Qez Qar Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr QauU QgV QbP Qayu Qag Qib Qd8 QtL Qayy QaA QkS QeJ QjH QBG Qb6l Qb6z QaQ Qbq Qbh QaR Qayw Ql7 Qfh Qoy Qb70 Qaz.
Definition Yf09 {F}(s:state 64 F)bs tx(X:word 64->N->Prop):=X(YE bs)52/\forall hp r,Yo s hp ->Ybd s hp r ->Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len.
Lemma Yf0A {F}(s t:state 64 F)bs tx X:Yl t=Yl s ->Yf09 s bs tx X ->Yf09 t bs tx X.
Proof.
intros Frame[K Old];split;[exact K|];intros hp r H R S.
apply(Old hp r);[change(Yo(Yl t)hp)in H;rewrite Frame in H;exact H|destruct R as(B&W&Wide&Content);refine(conj B(conj W(conj Wide _)));apply(YlA t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl(f_equal(@memaddrs 64 F)(eq_sym Frame)) (f_equal(@be 64 F)(eq_sym Frame)));intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))|change(Yj(Yl t)tx 40=Word(Yx r))in S;rewrite Frame in S;exact S].
Qed.
Theorem Yf0B {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->Yf09 u bs tx X ->Yf09 z bs tx X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained(K&Cover).
split;[exact K|]. intros top q Pt Q SlotT b0 len Piece.
pose proof Tables as(_&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn u tx _ _ spec T Member)as(xs&row&ys&Eq&Bind&W&Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G row InR))as R.
pose proof(proj2 Bind)as Slot;change(Yj u tx 40=Word(Yx row))in Slot.
pose proof(Yezm start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained spec Member hp row H R Slot top q Pt Q SlotT)as E.
subst q;exact(Cover hp row H R Slot b0 len Piece).
Qed.
Import Qb7A Qb79 Q8G QgJ QbF Qa6.
Lemma Yf0C {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->Yf09 s bs tx X ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X s dir out) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return rv),t) ->let Y:=YgY s t X in YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw Y t dir out) /\Yf09 t bs tx Y.
Proof.
intros owns M Sk Order Early[K Old]Init Run Y.
destruct(Yezz s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out M Sk Order Early K Old Init Run)as(Final&Covers).
exact(conj Final(conj(or_introl K)Covers)).
Qed.
End Qb7D.
Module Qb7E.
Import Base Classical.
Import words.
Import panSem.
Import QaA Qbd Qbs QaW Qa9 QaI Qn0.
Lemma Yf0D {F}(s:state 64 F)h hp bs tx msg old fresh warm os fs ws owns:List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->List.Forall2(YaR s bs)(block_rows++[YaF])os ->List.Forall2(YaR s tx)tx_rows fs ->List.Forall2(YaR s msg)message_access_rows ws ->Yc1 s h owns((os++fs)++ws) ->old=os/\fresh=fs/\warm=ws.
Proof.
intros B T W Final B1 T1 W1 G;split;[|split].
- apply(Yhx s hp h bs _ _ _ B B1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yhx s hp h tx _ _ _ T T1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yhx s hp h msg _ _ _ W W1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto.
Qed.
End Qb7E.
Module Qb7F.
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
Theorem Yf0E {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp old fresh warm,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) /\
Y7 t bs tx msg fence first owns/\(forall a,YB msg 176 a ->memory t a=memory s a) /\
forall hp warm,Yo s hp ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybd s hp r) ->forall r b k a,List.In r warm ->YZ r b k ->YB b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Disjoint Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yo in Ph;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ph;injection Ph as<-.
destruct(Yzp s bs tx msg fence first hp owns Rt H)as(os0&fs0&ws0&Block&TxRows&Warm&Gr&Recover).
assert(O:old=os0).
{ apply(Yhx s hp hp bs _ _ _ Bl Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(T:fresh=fs0).
{ apply(Yhx s hp hp tx _ _ _ Tr TxRows);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
set(rows0:=(old++fresh)++ws0).
set(pinned:=fun(b:word 64)(k:N)=>(b=bs/\k=80)\/(b=tx/\k=72)\/(b=msg/\k=176)\/exists r,List.In r rows0/\YZ r b k).
assert(Range:forall b k,Yuu pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]|(-> & ->)];try(unfold sourceBase in Low;lia).
destruct(proj1(proj1 Gr r I))as(L&W&Wide&Live);exact(Ycw s hp _ _ _ _ Live L Wide b k S). }
assert(Away:Yaw(Yuu pinned buf)index).
{ intros b k q m[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]|Buf]Seg.
- pose proof(Apart(n2w 88)(w2n bs+80-88)q m(or_introl(conj eq_refl eq_refl))Seg)as A.
unfold YV in*;change(w2n(n2w 88:word 64))with 88 in A;unfold sourceBase in Low;lia.
- apply(Apart _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
- destruct(proj1(Disjoint hp index H Name Ready q m Seg));[right|left];assumption.
- apply in_app_or in I as[I|I].
+apply(Apart _ _ _ _(or_intror(or_intror(ex_intro _ r(conj I S))))Seg).
+destruct(proj2(Disjoint hp index H Name Ready q m Seg)ws0 r b k Warm I(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))S);[right|left];assumption.
- exact(Scratch b k q m Buf Seg). }
destruct(YeDi initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
destruct allocation_record_names as[(G1&B1)(G2&B2)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Keep:forall a,Yh8 bs tx msg rows0 a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(r&b&k&I&S&Cell)]]].
- apply(Words bs 80 a(or_introl(conj eq_refl eq_refl))B);unfold YB in B;left;lia.
- apply(Words tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))T);unfold YB in T;right;lia.
- apply(Words msg 176 a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Msg);unfold YB in Msg;right;lia.
- apply(Words b k a(or_intror(or_intror(or_intror(ex_intro _ r(conj I S)))))Cell).
destruct(proj2(proj1 Gr r I)buf 64 b k Buf S);unfold YB in Cell;[right|left];lia. }
split.
{ intros h xs ys zs H0 BX TY WZ G0.
destruct(Yf0D s h hp bs tx msg old fresh ws0 xs ys zs owns Bl Tr Warm Gr BX TY WZ G0)as(<- & <- & <-);exact Keep. }
split;[exact(Recover t top Ptr A Span(Yar _ _ G1(allocation,s)C B1 _ _ Run) (Yar _ _ G2(allocation,s)C B2 _ _ Run)Dom Byte Keep)|].
split;[intros a W;apply Keep;right;right;left;exact W|].
intros h rs _ Rw Rready r b k a Member Seg Cell.
assert(E:rs=ws0)by(apply(Yhx s h hp msg _ _ _ Rw Warm Rready);intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
subst rs;apply Keep;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact Member|auto].
Qed.
End Qb7F.
Module Qb7G.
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
Import Qb7F.
Theorem Yf0F {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Y7 t bs tx msg fence first owns/\(forall a,YB msg 176 a ->memory t a=memory s a) /\
forall hp warm,Yo s hp ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybd s hp r) ->forall r b k a,List.In r warm ->YZ r b k ->YB b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run.
exact(proj2(Yf0E initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)).
Qed.
End Qb7G.
Module Qb7H.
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
Theorem Yf0G {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint Run.
destruct(Yf0F initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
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
split;[exact Final|exists top,more,records,zones,old,fresh,(YdD index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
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
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qb7H.
Module Qb7I.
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
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab.
Theorem Yf0H {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhH false)s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(YhH false,s)=(Some(panSem.Return rv),t) ->YnH s t tx/\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128/\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YMr bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yx index)+88<=w2n hp)by(exact(proj2(Yde s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,Yuu pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(Ycw s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yaw(Yuu pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Yde s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeDi initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&_&_&_&_&_&_&Words).
split.
- split.
+unfold Yj;apply(Words tx 72);[left;right;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+intros aw Slot off In;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybn s tx _ _ spec Tr ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &W&Str).
change(Yj s tx 16=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:YZ q(Yx q)88)by(left;auto).
assert(Pin:pinned(Yx q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
unfold Yj;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
*unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q)_ _ _ _ Own Seg);[right|left];lia.
- intros a Lo[End|(End&Outside)].
+apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+apply(Words(n2w 88)prefix);[right;auto|unfold YB,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qb7I.
Module Qb7J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiN Qpr QrI QpA QQe QXC Qkm Qaxm Qae Qiv Qfp Qad Qaq QaP Qas Qzn Qyc QBG QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qb6o Qay6 QdW Qjs Qdh QaI QQ Qb6l QeJ QjH Qb74 QOG Qcp Qep QC8 Qb75 Qd8.
Lemma Yf0I {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out low length:Ye7 X origin s hp rows R out ->accounts_at s hp dir(Yu6 rows R X)(YF2 rows)ks ns ord half ->YcM s hp dir parts records zones ->Ywb dir records zones low ->X(n2w 88)length ->low<=88+length ->forall b len,Yezq s hp dir rows R ks ns ord half parts records zones b len ->low<=w2n b.
Proof.
intros Group AT Dir Floor Old End b len Phys.
destruct(Yezr X origin s hp dir rows R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L&Size&_).
assert(Use:YV(n2w 88)length b len ->low<=w2n b)by(change(88+length<=w2n b \/w2n b+len<=88 ->low<=w2n b);lia).
destruct Phys as[[Reg|Table]|Piece].
- apply Use;destruct(proj1(proj2(proj1 Group))_ _ Old)as(_&_&_&Lists&Rows).
destruct Reg as[V|[[]|(ad&r&Member& [T|(-> & ->)])]];[exact(Lists b len V)|exact(proj1(Rows ad r Member)b len T)|exact(proj2(Rows ad r Member))].
- pose proof(YJm s hp dir _ _ _ b len _ _(Y2G _ _ _ _ _ ks ns ord half AT)
(YV5 s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Old)))as Disj.
apply Use;unfold YV in*;tauto.
- exact(Yu2 s hp dir parts records zones low(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
Qed.
End Qb7J.
Module Qb7K.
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
Import Qb71 Qau5 Qq7 Qeb QwY Q4x Qau7 QgJ QJR.
Import Q7c Qbs Qcm ProtectedGlobal Qdd.
Theorem Yf0J {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in
YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\
YnH s t tx/\forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Proof.
intros base owns Piece M K Low Hi Inv Run.
destruct(YLJ s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
split;[exact(YebE s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv(or_introl(conj eq_refl eq_refl))Low Hi Own G D Byte Words)|].
exact(conj(YeoZ s t bs tx msg fence first owns buf 64(proj1 Inv)Own ltac:(lia)Hi Words)Words).
Qed.
End Qb7K.
Module Qb7L.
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
Import Qb7K Q7c ProtectedGlobal Qb3N.
Theorem Yf0K {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(p,s)=(None,t) ->YbA t msg.
Proof.
intros owns Piece M K Low Hi Inv Stable Run.
destruct(proj1 Inv)as(hp&os&fs&ws&H&_).
destruct(YLJ s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yeq8 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp 0 Inv Stable H(N.le_refl _)ltac:(lia)ltac:(lia)Low Hi _ D Byte _).
- refine(ProtectedGlobal.globals_check_sound(Yag false)_(Yv5 _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
- intros a _ _;exact(Words a).
Qed.
End Qb7L.
Module QYk.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import Qb7K Q7c Qb7L Q4x ProtectedGlobal QaA Qbh Qb9 Qbd Qbs Qbq QaQ.
Definition YBC {F}(s:state 64 F)bs(X:word 64->N->Prop):=forall hp r,Yo s hp ->YaB s hp r ->
(Yj s bs 72=Word(Yx r) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r))) ->forall b len,YZ r b len ->X b len.
Lemma Yf0L {F}(s t:state 64 F)bs X:Yl t=Yl s ->YBC s bs X ->YBC t bs X.
Proof.
intros E Old hp r H R S;apply(Old hp r);[change(Yo(Yl t)hp)in H;now rewrite E in H|change(YaB(Yl t)hp r)in R;now rewrite E in R|].
destruct S as[B|I];[left;change(Yj(Yl t)bs 72=Word(Yx r))in B;now rewrite E in B|right;change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx r)))in I;now rewrite E in I].
Qed.
Theorem Yf0M {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop)out:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YBC s bs X ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X s dir out) ->evaluate(p,s)=(None,t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X t dir out) /\YBC t bs X.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Run.
pose proof(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yf0J s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
split.
- refine(Yezs X origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ hp(conj Stop(conj Al(conj(N.le_refl _)Max))))_ Dom Byte(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)Final).
intros b len a Phys Cell0;apply Words;pose proof(Y4y X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len Phys)as Away;unfold YB,YV in*;lia.
- assert(Own:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaB s hp r ->(forall b len,YZ r b len ->YV buf 64 b len) ->YBW t(Yx r)=YBW s(Yx r)).
{ intros r Rdy A;assert(S:YZ r(Yx r)88)by(left;auto).
pose proof(Yde s hp r _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx r)off=Yj s(Yx r)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YV in A;lia. }
unfold YBW,YN9;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,YaB s hp q/\Yx q=Yx r/\(Yj s bs 72=Word(Yx q) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx q))) /\(forall b len,YZ q b len ->YV buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yx q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ(or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q&Q&Id&Old&Away).
assert(E:r=q)by(rewrite<-(YqV t h r(YaQ t h r Rt)),<-Id,(Same q Q Away);exact(YqV s hp q(YaQ s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End QYk.
Module QR6.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import Qb7K Q7c Qb7L Q4x ProtectedGlobal QaA Qbh Qbd Qbs Qbq QaQ.
Import QYk Qb9 Qcj.
Definition YRH {F}(s t:state 64 F) (p:word 64):=forall a,YB p 88 a ->memory t a=memory s a.
Theorem Yf0N {F}(s t:state 64 F)hp bs block ix(X:word 64->N->Prop):Yo s hp ->YaB s hp block ->YaB s hp ix ->Yj s bs 72=Word(Yx block) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->Yj t bs 72=Yj s bs 72 ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YRH s t(Yx block) ->YRH s t(Yx ix) ->YBC s bs X ->YBC t bs X.
Proof.
intros Hp B I Field Name Cell NameEq HB HI Cover.
assert(Same:forall h r q,YaB t h r ->YaB s hp q ->Yx r=Yx q ->YRH s t(Yx q) ->r=q).
{ intros h r q R Q Eq Keep;assert(End:w2n(Yx q)+88<=w2n hp)by(exact(proj2(Yde s hp q _ _ Q(or_introl(conj eq_refl eq_refl))))).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx q)off=Yj s(Yx q)off).
{ intros off O;unfold Yj;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YBW t(Yx q)=YBW s(Yx q))by(unfold YBW,YN9;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite<-(YqV t h r(YaQ t h r R)),Eq,D;exact(YqV s hp q(YaQ s hp q Q)). }
intros h r P R[FieldT|NameT].
- assert(E:r=block)by(apply(Same h r block R B);[congruence|exact HB]).
subst r;exact(Cover hp block Hp B(or_introl Field)).
- assert(E:r=ix)by(apply(Same h r ix R I);[rewrite NameEq,Name in NameT;now injection NameT|exact HI]).
subst r;exact(Cover hp ix Hp I(or_intror Name)).
Qed.
End QR6.
Module Qb7M.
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
Import Qayr QC7 QaW Qa9 QaH Qez Qar Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr QauU QgV QbP Qayu Qag Qib Qd8 QtL Qayy QaA QkS QeJ QjH QBG Qb6l Qb6z QaQ Qbq Qbh QaR Qayw QR6 QYk Qev.
Import ListNotations.
Theorem Yf0O {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->forall X,YBC u bs X ->YBC z bs X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb6 20(YZ r)key/\ Ybd u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeay x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeb2 start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(YebB u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
intros X Cover.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn u bs _ _ YaF B Member)as(xs&q&ys&Eq&Bind&W&Str).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ys0));apply in_map_iff;exists(f,cmd);auto. }
assert(Closed:keeps_key(Yag false)YeEc cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)|lookup_merge_table_body Look(Yi guestFn_add_code_change)|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)];reflexivity. }
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Scan At))))as Code.
eapply(Yf0N u z hp bs q ix X);[exact H|exact(Strong q InQ(or_introl Old))|exact Ready|exact(proj2 Bind)|exact Name| |exact(Yar _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)| | |exact Cover].
- unfold Yj;apply(Keep bs 80);[exact(proj1 Regions)|unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- intros a InA;apply(Keep _ 88 a(Sep q InQ _ _(or_introl(conj eq_refl eq_refl)))InA).
- intros a InA;apply(Keep _ 88 a(SI _ _(or_introl(conj eq_refl eq_refl)))InA).
Qed.
End Qb7M.
Module QWM.
Import QaA Qn0.
Import Base Classical.
Import words.
Import panSem.
Import Qb7C Qb7B Qay9 QeJ QjH QBG Qdh QaI Qbh QaQ QaR QbQ QaW Qa9 Qbq Qb9 Qae QaP Qaq Qfh Qa3 Qas QaH Qef QY QU Qad QzZ Qoh QC8.
Open Scope N_scope.
Import Q8G QtL Qez QkS Qep Qcj Qbs QHb Qd6 QRu Qdc QcK Qbd Qd4 Qak QR6 QZ QbA.
Lemma Yf0P {F}(s t:state 64 F)base specs xs ys:List.Forall2(YaR s base)specs xs ->List.Forall2(YaR t base)specs ys ->
(forall spec,List.In spec specs ->Yj t base(record_offset spec)=Yj s base(record_offset spec)) ->forall q,List.In q ys ->exists r,List.In r xs/\Yx q=Yx r.
Proof.
intros B;revert ys;induction B as[|spec r rest rs Bound Tail IH];intros ys T Words q J;inversion T;subst;[contradiction|].
lazymatch goal with Other:YaR t base spec ?peer|-_=>destruct J as[<-|J];[exists r;split;[now left|pose proof(proj2(proj1 Bound))as E;pose proof(proj2(proj1 Other))as E2;change(Yj t base(record_offset spec)=Word(Yx peer))in E2;rewrite Words in E2 by(now left);congruence]|]end.
destruct(IH _ ltac:(eassumption) (fun sp InS=>Words sp(or_intror InS))q J)as(item&I&E);exists item;auto using in_cons.
Qed.
Lemma YFX {F}(s t:state 64 F)hp top r q:Ybd s hp r ->Ybd t top q ->Yx q=Yx r ->YRH s t(Yx r) ->q=r.
Proof.
intros R Q Eq Keep;pose proof R as(Base&Width&Stride&Live).
destruct(Ycw s hp _ _ _ _ Live Base Stride _ _(or_introl(conj eq_refl eq_refl)))as(_&_&End).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx r)off=Yj s(Yx r)off).
{ intros off O;unfold Yj;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YBW t(Yx r)=YBW s(Yx r))by(unfold YBW,YN9;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite<-(YqV t top q Q),Eq,D;exact(YqV s hp r R).
Qed.
Theorem Yf0Q {F}(s t:state 64 F)bs tx msg owns hp old fresh warm(X Y:word 64->N->Prop):Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->Yjy s bs tx msg owns X ->
(forall b len,X b len ->Y b len) ->
(forall spec,List.In spec(block_rows++[YaF]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
(forall r q top,List.In r((old++fresh)++warm) ->Yo t top ->Ybd t top q ->Yx q=Yx r ->q=r \/(forall b len,YZ q b len ->Y b len)) ->Yjy t bs tx msg owns Y.
Proof.
intros Hp B T W G Cover Ext Bs Ts Msg Class top os fs ws H B1 T1 W1 G1 a At.
assert(Older:Yh8 bs tx msg((old++fresh)++warm)a ->exists b len,Y b len/\YB b len a).
{ intros A;destruct(Cover hp old fresh warm Hp B T W G a A)as(b&len&Xb&C);exists b,len;auto. }
destruct At as[C|[C|[C|(q&b&len&I&Seg&Cell)]]];[apply Older;now left|apply Older;right;now left|apply Older;right;right;now left|].
assert(Origin:exists r,List.In r((old++fresh)++warm) /\Yx q=Yx r).
{ apply in_app_or in I as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(Yf0P s t bs _ _ _ B B1 Bs q J)as(r&K&E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yf0P s t tx _ _ _ T T1 Ts q J)as(r&K&E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yf0P s t msg _ _ _ W W1 Msg q J)as(r&K&E);exists r;split;[apply in_or_app;auto|exact E]. }
destruct Origin as(r&J&Eq);destruct(Class r q top J H(proj1(proj1 G1 q I))Eq)as[->|New].
- apply Older;right;right;right;exists r,b,len;auto.
- exists b,len;auto.
Qed.
End QWM.
Module Qb7N.
Import QcK.
Import panLang.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import Qb7K Q7c Qb7L Q4x ProtectedGlobal QaA Qbh Qbd Qbs Qbq QaQ.
Import QYk Qb9 Qcj QR6 QjO QWM QHb Qb7D Qd6 QnK QZa.
Lemma YSt {F}(s t:state 64 F)bs tx msg owns X:Yl t=Yl s ->Yjy s bs tx msg owns X ->Yjy t bs tx msg owns X.
Proof.
intros E Cov hp old fresh warm H B T W G.
apply(Cov hp old fresh warm).
- change(Yo(Yl s)hp);rewrite<-E;exact H.
- change(List.Forall2(YaR(Yl s)bs)(block_rows++[YaF])old);rewrite<-E;exact B.
- change(List.Forall2(YaR(Yl s)tx)tx_rows fresh);rewrite<-E;exact T.
- change(List.Forall2(YaR(Yl s)msg)message_access_rows warm);rewrite<-E;exact W.
- eapply YkI;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)(eq_sym E))|exact(f_equal(@be 64 F)(eq_sym E))|].
intros;exact(f_equal(fun z=>memory z _)(eq_sym E)).
Qed.
Lemma Yf0R {F}(s:state 64 F)bs tx msg owns(X Y:word 64->N->Prop):
(forall b len,X b len ->Y b len) ->Yjy s bs tx msg owns X ->Yjy s bs tx msg owns Y.
Proof. intros Ext C hp os fs ws H B T W G a A;destruct(C hp os fs ws H B T W G a A)as(b&len&Xb&V);exists b,len;auto. Qed.
Theorem Yf0S {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->Y7 s bs tx msg fence first owns ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Yjy s bs tx msg owns X ->(forall b len,X b len ->Y b len) ->(forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->forall b len,YZ r b len ->Y b len) ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->Yjy t bs tx msg owns Y.
Proof.
intros owns M(hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&B&T&W&Gr&ND&Bounds)
(_&h0&parts&records&zones&os&fs&ix&Ptr&Dir&Bt&Tt&Gt&Strong&Rest)Cov Ext Mark Run.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF B Member)as(xs&r&ys&Eq&Slot&Wd&Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R&Apart).
destruct(YoV s t bs(Yx r)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&Tab&Key&Val&Body).
assert(Ge:Yc1 en hp owns((old++fresh)++warm)).
{ eapply YkI;[exact Gr|reflexivity|exact(f_equal(@memaddrs 64 F)Entry)|exact(f_equal(@be 64 F)Entry)|];intros;exact(f_equal(fun z=>memory z _)Entry). }
pose proof(proj1(proj1 Ge r InR))as Re.
assert(He:Yo en hp)by(change(Yo(Yl en)hp);now rewrite Entry).
assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Entry).
assert(Keep:forall p size a,88<=w2n p ->24<=size ->w2n p+size<=w2n hp ->
(forall c k,YZ r c k ->YV p size c k) ->YB p size a ->memory t a=memory s a).
{ intros p size a Low Wide End Sep Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(Ykr en fin hp r key(n2w 1)ret Re He Max Me Tab Key Val Body p size a Low Wide End);[|exact Cell].
apply(proj1(Yfk(fun c k=>c=p/\k=size)r));[intros c k x len[-> ->]In;exact(Sep x len In)|auto]. }
assert(Record:forall p size a,owns p size ->YB p size a ->memory t a=memory s a).
{ intros p size a O C;destruct(Bounds p size O)as(L&K&End);exact(Keep p size a L K End(fun c k S=>Apart p size c k O S)C). }
assert(BsWord:forall off,off+8<=80 ->Yj t bs off=Yj s bs off).
{ intros off Off;unfold Yj;apply(Record bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Yf0Q s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply BsWord;apply in_app_or in J as[J|[<-|[]]];[exact(YiG _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;assert(Off:record_offset sp+8<=72)by(unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity).
unfold Yj;apply(Record tx 72);[left;left;right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
unfold Yj;apply(Record fence(w2n first-w2n fence));[left;right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(Yx p=Yx r))as[Same|Different].
+right;destruct(Ybn t bs _ _ YaF Bt Member)as(us&row&vs&Er&SlotT&_).
assert(Old:List.In row os)by(rewrite Er;apply in_elt).
assert(Rt:YaB t h0 row)by(apply Strong;[apply in_or_app;auto|auto]).
pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yj s bs 72=Word(Yx r))in S0;change(Yj t bs 72=Word(Yx row))in S1.
assert(EqR:q=row)by(apply(Ya8 t top h0 q row Q(YaQ t h0 row Rt));rewrite BsWord in S1 by lia;congruence).
subst q;exact(Mark h0 row Ptr Rt S1).
+left;apply(YFX s t hp top p q(proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:YZ p(Yx p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base&Width&Stride&Live).
destruct(Ycw s hp _ _ _ _ Live Base Stride _ _ Header)as(L&Size&End).
apply(Keep(Yx p)88);try assumption.
intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence)_ _ c k Header S).
Qed.
End Qb7N.
Module Qb7O.
Import Qn0.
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
Import Qayr QC7 QaW Qa9 QaH Qez Qar Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr QauU QgV QbP Qayu Qag Qib Qd8 QtL Qayy QaA QkS QeJ QjH QBG Qb6l Qb6z QaQ Qbq Qbh QaR Qayw Qb5D QHb Qayx Qd6.
Import ListNotations.
Theorem Yf0T {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->forall X,Yjy u bs tx msg owns X ->Yjy z bs tx msg owns X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb6 20(YZ r)key/\ Ybd u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeay x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeb2 start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(YebB u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
intros X Cover;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yevk u z bs tx msg fence first hp stop owns X Runtime H(proj1 Grow)Dom Byte Cover).
intros os fs ws Block Tr Warm Gr.
assert(Part:forall r,List.In r(os++fs) ->Ybd u hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(Yhx u hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(Yhx u hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;intros a[C|[C|[C|(r&base&len&I&Seg&C)]]].
- exact(Keep bs 80 a(proj1 Regions)C).
- exact(Keep tx 72 a(proj1(proj2 Regions))C).
- exact(Keep msg 176 a(proj1(proj2 Heat))C).
- apply(Keep base len a);[|exact C]. apply in_app_or in I as[Early|Hot];[exact(Sep r Early base len Seg)|].
exact(Yeb7 u hp parts records zones msg(proj2 Heat)ws Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot base len Seg).
Qed.
End Qb7O.
Module Qvx.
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
Import Qayr QaR QC7 QaW Qa9 QaQ Qbq QaH Qez Qar Qau0 Qep QbA Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO QiG QQr Qayw QauU QgV QbP Qayu Qag Qib Qd8 QtL Qayy QaA QkS.
Import QeJ QZa Qb66 QawH QiA Qet SiteTracker Qew Qfw.
Import Qb67 Qb68 QfG Qb69 QjH QBG Qb7D QYk Qb7M Qb7N QHb Qb7O.
Definition Ydn {F}(s:state 64 F)(bs tx buf arr msg:word 64)owns X:=Yf09 s bs tx X/\ X buf 64/\ X(n2w 88)(w2n arr+128-88) /\ YBC s bs X/\ Yjy s bs tx msg owns X.
Lemma Yzv {F}(s t:state 64 F)bs tx buf arr msg owns X:Yl t=Yl s ->Ydn s bs tx buf arr msg owns X ->Ydn t bs tx buf arr msg owns X.
Proof. intros E(Mk&Buf&P&C&Look);exact(conj(Yf0A s t bs tx X E Mk)(conj Buf(conj P(conj(Yf0L s t bs X E C)(YSt s t bs tx msg owns X E Look))))). Qed.
End Qvx.
Module Qb7P.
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
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU.
Theorem Yf0U {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoV s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(YerF en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(Y0j en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(Yeof en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words).
split;[exact(YrG fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End Qb7P.
Module Qb7Q.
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
Theorem Yf0V {F} root(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->reached root start block_lookup_tail s ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->
(forall u v r,reached root start after_block_read u ->Tables u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->Tables v) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Tables t.
Proof.
intros owns Tables M At Init Arg Slot Row Witness Run.
assert(Transfer:forall u v:state 64 F,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ypq root start s t addr ret At(proj1 M)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Transfer s t Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Se:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(Ie:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yf0U en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me(Transfer s en Entry Init)In Se Ie Exec)as(Tf&_).
exact(Transfer last t Exit(Witness before last ret Visit(Transfer fin before Next Tf)RunW)).
Qed.
End Qb7Q.
Module Qb7R.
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
Import Qb37 Qb36 Ql7 Qb3L Qb3l QSn Qoy.
Theorem Yf0W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->List.In spec(block_rows++[YaF]) ->Yj s bs(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
destruct(Ybn s bs _ _ spec Bl Member)as(xs&q&ys&Eq& (_&Field) &Fmt&Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Qr:Ybd s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(Ykr s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeq6 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L&Size&End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:old=os)by(apply(Yhx s hp hp bs _ _ _ Bl Br);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]).
apply in_or_app;left;apply in_or_app;left;rewrite<-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(Yfk owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YB in*;lia.
- intros b k a Seg Cell;destruct Ready as(L&W&Wide&Live).
destruct(Yhi s hp _ _ _ _ Live L Wide b k Seg)as(Lb&Min&End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(Yfk(YZ index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(YerC s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End Qb7R.
Module Qb7S.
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
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7R QfG Qb69.
Theorem Yf0X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns M Inv Stable Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoV s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
apply(YnT fin t msg Exit).
exact(Yf0W en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF _ addr(n2w 1)rv Ie(YnT s en msg Entry Stable)Member D Me T K V Body).
Qed.
End Qb7S.
Module Qb7T.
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
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL QfG Qb3N Q1i Qbh Qb9 QaQ QU QY QZ QbQ Qbq.
Theorem Yf0Y input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YnH en last tx/\forall b len a,owns b len ->YB b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
split.
- split.
+unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros aw Slot off InOff;set(peer:=Build_record_table 16 20 24 32).
destruct(Ybn en tx _ _ peer Tr ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &W&Stride).
change(Yj en tx 16=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V&Wd&Wide&Live) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;auto).
destruct(Ycw en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YV in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B[L0 E]Lo;destruct(Bounds b len B)as(_&_&End);apply Old;lia.
Qed.
End Qb7T.
Module Qb7U.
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
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb6B Q1i.
Theorem Yf0Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YnH s t tx/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoV s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
destruct(Yeyi en fin bs pl rows n bo arr tx log buf msg fence first packet stop YaF _ addr(n2w 1)rv Member D T K V Me(proj1 Ie)Body)as((Aw&Fields) &Kept).
split.
- split.
+change(Yj(Yl t)tx 16=Yj(Yl s)tx 16);rewrite Exit,<-Entry;exact Aw.
+intros aw AwSlot off I;change(Yj(Yl t)aw off=Yj(Yl s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(Yj(Yl en)tx 16=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End Qb7U.
Module Qb7V.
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
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qb3Q Qb75 QjH QBG QpA Qdh Qb7J Qd8 Qb76 Qb74 Qpr QrI.
Theorem Yf0a input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)out prefix:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->YdP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X en dir out) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YdP last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X last dir out).
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Run Time.
pose proof(Yeg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YeqR input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yhw after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yar _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
refine(Yezs X origin en last hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Me AT(ex_intro _ next(conj Hn(conj Align Grow)))_ Dom Byte Gl Final).
assert(Lower:Ywb dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
intros b len a Phys Cell0;pose proof(Yf0I X origin en hp dir registry R ks ns ord half parts records zones out lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yezr X origin en hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(_&_&End).
apply(YjW en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max ltac:(unfold YB in Cell0;lia)Nib);unfold lo,YB in*;try assumption;lia.
Qed.
End Qb7V.
Module Qb7W.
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
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key YeI3)(functions guestAst) &&keeps_key key YeI3 setter)[strlit "bs";strlit "ts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb7A.
Theorem Yf0b {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yh6 s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp top r q,Yo s hp/\Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\YaB s hp r/\YaB t top q/\Yx r=dst/\Yx q=dst/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\
forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros owns M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S Row ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybn s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
destruct(Ybn s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(YeHv s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya8 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(SourceMember:List.In source(pre++target::tail))by(exact(proj2(middle_members pre tail target source)(or_intror Peer))).
destruct(YeIT s hp owns(pre++tail)target source key(proj1(proj1 Gr source SourceMember))Peer ltac:(congruence)ltac:(congruence))as(Fit&Q).
destruct(YeIa s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
exists hp,top,target,(YdD target arrays).
exact(conj Ptr(conj P(conj Al(conj Span(conj Rq(conj Ready(conj(eq_sym Di)(conj(eq_sym Di)Origin)))))))).
Qed.
End Qb7W.
Module Qb7X.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import Qb7W QSn Qb3m Qbd QDs Qoy.
Theorem Yf0c {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop)out:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgY s t X in mapped s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X s dir out) ->
(forall h r,Yo s h ->YaB s h r ->Yx r=dst ->forall c k,YZ r c k ->X c k) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yh6 s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw Y t dir out) /\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\exists top q,Yo t top/\YaB t top q/\Yx q=dst/\forall b len,YZ q b len ->Y b len.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Run.
pose proof(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YerF s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(Yf0b s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybn s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya8 s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yx item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yar _ _(proj1 accounts_key_preserved)(Yi guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(Yezu X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>Yezx s t hp top X H T)).
intros b len a Phys Cell0;destruct(Yezr X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L&Width0&End).
apply(Ykr s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Width0 End);[|exact Cell0].
apply(proj1(Yfk(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Piece;exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones out p size Group AT Dir(Cov hp r H Ready Id p size Piece)(Sep r InR p size Piece)b len Phys).
- split;[exact W|]. exists top,q;refine(conj Hit(conj New(conj IdT _))).
exact(Yezy s t hp top X r q H Hit New(eq_trans IdT(eq_sym Id))Origin(Cov hp r H Ready Id)).
Qed.
End Qb7X.
Module Qb7Y.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import Qb7W Qb3m Qbd QDs Qoy Qb7X QnK Qb9 Qk4 QSn Qasu.
Theorem Yf0d {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->forall h r,Yo t h ->YaB t h r ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r)) ->exists hp,Yo s hp/\YaB s hp r/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)).
Proof.
intros owns M Plain Addr Run top row Pt Rt EndName.
pose proof(proj1 Plain)as(h0&os&fs&ws&Hh&Al&Max&BL&TL&MF&Fst&Limit0&Bs&_).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(E:hp=h0)by(unfold Yo in H,Hh;rewrite H in Hh;now injection Hh);subst h0.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF B Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
pose proof(Strong q InQ(or_introl Old))as Rq.
destruct(YoV s t bs(Yx q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&Tab&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);now rewrite Entry).
assert(Re:YaB en hp q)by(change(YaB(Yl en)hp q);rewrite Entry;exact Rq).
assert(Index:YaB en hp ix)by(change(YaB(Yl en)hp ix);rewrite Entry;exact Ready).
assert(Names:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false)).
{ change(FLOOKUP(globals(Yl t))(Yag false)=FLOOKUP(globals(Yl s))(Yag false)).
rewrite Exit,<-Entry;apply(YB9 en fin ret Me Body);cbn;tauto. }
rewrite Names,Name in EndName;injection EndName as Id.
assert(Away:Yaw(YZ ix)q).
{ apply YBD;intros b len c k S I;exact(IXapart b len c k(or_intror(or_intror(ex_intro _ q(conj InQ S))))I). }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx ix)off=Yj s(Yx ix)off).
{ intros off O;change(Yj(Yl t)(Yx ix)off=Yj(Yl s)(Yx ix)off);rewrite Exit,<-Entry.
set(tab:=Yx ix);assert(Seg:YZ ix tab 88)by(left;auto).
destruct(YaQ en hp ix Index)as(L&W0&Wide&Live);destruct(Ycw en hp _ _ _ _ Live L Wide tab 88 Seg)as(Low&Size&End).
unfold Yj;apply(Ykr en fin hp q key(n2w 1)ret(YaQ en hp q Re)Pe Max Me Tab K V Body tab 88 _ Low Size End(proj1(Yfk _ _)Away _ _ Seg)).
assert(off+8<=88)by(cbn in O;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YBW t(Yx ix)=YBW s(Yx ix))by(unfold YBW,YN9;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:row=ix)by(rewrite<-(YqV t top row(YaQ t top row Rt)),<-Id,D;exact(YqV s hp ix(YaQ s hp ix Ready))).
subst row;exists hp;auto.
Qed.
End Qb7Y.
Module Qb7Z.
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
Import QHq Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qb3Q Qb75 QjH QBG QpA Qdh Qb7J Qd8 Qb76 Qb74 Qpr QrI Qb9 Qbh Qcj QbA QbP.
Lemma Yf0e {F}(s t:state 64 F)(lo:N)(hp tab:word 64):lo<=w2n tab ->w2n tab+88<=w2n hp ->
(forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->YBW t tab=YBW s tab.
Proof.
intros Low End Keep;assert(Fields:forall i,i+8<=88 ->Yj t tab i=Yj s tab i).
{ intros i Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold YBW,YN9;repeat rewrite Fields by lia;reflexivity.
Qed.
Theorem Yf0f input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall h r,Yo last h ->YaB last h r ->FLOOKUP(globals last)(Yag false)=Some(ValWord(Yx r)) ->exists hp,Yo en hp/\YaB en hp r/\FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx r)).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
rewrite(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run)in NameT.
change(FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx r)))in NameT.
rewrite Name in NameT;injection NameT as Eq.
assert(End:w2n(Yx ix)+88<=w2n hp)by(exact(proj2(Yde en hp ix _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
assert(Er:r=ix)by(rewrite<-(YqV last h r(YaQ last h r R)),<-Eq, (Yf0e en last lo hp(Yx ix)ltac:(lia)End Old);exact(YqV en hp ix(YaQ en hp ix Ready))).
subst r;exists hp;auto.
Qed.
End Qb7Z.
Module Qb7a.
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
Import QHq Qk4 Qig QCn Qb3K QeJ QaA QaI Qar QbF QsG QsO QtL Qb3Q Qb75 QjH QBG QpA Qdh Qb7J Qd8 Qb76 Qb74 Qpr QrI Qb9 Qbh Qcj QbA QbP Qb7Z Qbq QaQ QaR Qbd.
Theorem Yf0g input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall h r,Yo last h ->YaB last h r ->Yj last bs 72=Word(Yx r) ->exists hp,Yo en hp/\YaB en hp r/\Yj en bs 72=Word(Yx r).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn en bs _ _ YaF B Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q old)by(rewrite Eq;apply in_elt);assert(InAll:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InAll(or_introl InQ))as Rq;pose proof(proj2 Slot)as Field;change(Yj en bs 72=Word(Yx q))in Field.
destruct Runtime as(heap0&os0&fs0&ws0&Ptr0&_&_&BL&TL&MF&Fst&Limit0&_).
assert(E:heap0=hp)by(unfold Yo in Ptr0,Ptr;rewrite Ptr in Ptr0;now injection Ptr0);subst heap0.
assert(Kept:Yj last bs 72=Yj en bs 72)by(unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(EqR:Yx q=Yx r)by congruence.
assert(Seg:YZ q(Yx q)88)by(left;auto).
assert(Own:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx(n2w 88)(w2n bs+80-88)).
{ left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(proj2(proj1 G q InAll)_ _ _ _ Own Seg)as Away;change(88+(w2n bs+80-88)<=w2n(Yx q) \/w2n(Yx q)+88<=88)in Away.
assert(End:w2n(Yx q)+88<=w2n hp)by(exact(proj2(Yde en hp q _ _ Rq Seg))).
assert(Er:r=q)by(rewrite<-(YqV last h r(YaQ last h r R)),<-EqR, (Yf0e en last lo hp(Yx q)ltac:(pose proof(proj1 Rq);unfold sourceBase in*;lia)End Old);exact(YqV en hp q(YaQ en hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qb7a.
Module Qb7b.
Import QaA Qn0.
Import Base Classical.
Import words.
Import panSem.
Import Qb7C Qb7B Qay9 QeJ QjH QBG Qdh QaI Qbh QaQ QaR QbQ QaW Qa9 Qbq Qb9 Qae QaP Qaq Qfh Qa3 Qas QaH Qef QY QU Qad QzZ Qoh QC8.
Open Scope N_scope.
Import Q8G QtL Qez QkS Qep Qcj Qbs QHb Qd6 QRu Qdc QcK Qbd Qd4 Qb5D.
Theorem Yf0h {F}(s t:state 64 F)bs tx msg fence first owns buf(X:word 64->N->Prop):Y7 s bs tx msg fence first owns ->owns buf 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yjy s bs tx msg owns X ->Yjy t bs tx msg owns X.
Proof.
intros R Buf Low High Dom Byte Keep Cov.
pose proof R as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yevk s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply Keep;unfold YB in*;try lia.
pose proof(proj2(proj1 Gr r I)buf 64 b len Buf S);unfold YV in*;lia.
Qed.
Theorem Yf0i {F}(s t:state 64 F)bs tx msg fence first owns lo(X:word 64->N->Prop):Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yjy s bs tx msg owns X ->Yjy t bs tx msg owns X.
Proof.
intros R Prefix Low Dom Byte Keep Cov.
pose proof R as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yevk s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YB in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(Ycw s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len Prefix S)as Away;unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qb7b.
Module Qb7c.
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
Import QHq Qk4 Qig QCn Qb3K QeJ QaA QaI Qar QbF QsG QsO QtL Qb3Q Qb75 QjH QBG QpA Qdh Qb7J Qd8 Qb76 Qb74 Qpr QrI Qb9 Qbh Qcj QbA QbP Qb7Z Qbq QaQ QaR Qbd Qb7b QHb Qb7K Q7c Qdd.
Theorem Yf0j input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall X,Yjy en bs tx msg owns X ->Yjy last bs tx msg owns X.
Proof.
intros owns D start At Nib lo L F I U P Init Run Time X Cover.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf0i en last bs tx msg fence first owns lo X Runtime _ L Dom Byte _ Cover).
- left;left;left;unfold Ybq;right;right;right;right;right;auto.
- intros h H a Lo End;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact(Old a Lo End).
Qed.
Theorem Yf0k {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->Yjy s bs tx msg owns X ->Yjy t bs tx msg owns X.
Proof.
intros owns Piece M K Low Hi T Run Cov.
destruct(Yf0J s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi T Run)as(_&_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf0h s t bs tx msg fence first owns buf X(proj1 T)_ Low Hi Dom Byte Words Cov).
left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
Qed.
End Qb7c.
Module Q1x.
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
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj Qai QaV QfG Qb69 Qb7S Qb7P Qb3O QZa QiQ Qb7T Qb7U Q1i Qb7V QBG QjH Qas Qaq Qae Qb7Y Qb7Z Qb7a QbP.
Definition YLI {F}(s t:state 64 F):=forall h r,Yo t h ->YaB t h r ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r)) ->exists hp,Yo s hp/\YaB s hp r/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)).
Lemma YCa {F}(s u t:state 64 F):YLI s u ->YLI u t ->YLI s t.
Proof. intros A B h r H R N;destruct(B h r H R N)as(p&P&Q&T);exact(A p r P Q T). Qed.
Lemma YFq {F}(s t:state 64 F):Yl t=Yl s ->YLI s t.
Proof.
intros E hp r P R Name;exists hp;split;[change(Yo(Yl t)hp)in P;now rewrite E in P|split;[change(YaB(Yl t)hp r)in R;now rewrite E in R|change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx r)))in Name;now rewrite E in Name]].
Qed.
Definition Yf0l {F}(s:state 64 F)bs(X:word 64->N->Prop):=forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len.
Lemma Yf0m {F}(s t:state 64 F)bs X:Yl t=Yl s ->Yf0l s bs X ->Yf0l t bs X.
Proof. intros E Old h r H R S;apply(Old h r);[change(Yo(Yl t)h)in H;now rewrite E in H|change(YaB(Yl t)h r)in R;now rewrite E in R|change(Yj(Yl t)bs 72=Word(Yx r))in S;now rewrite E in S]. Qed.
Import Qb7N Qb7c QHb.
End Q1x.
Module Qb7d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qay9 Q8G Qb7B Qb7C Qev Qas QBN QrI QpA Qay7 Qay8 Qay6 Qoh Qaq Qa3 Qcj QaI Qkm QbP Qbh Qae Qad.
Open Scope N_scope.
Definition Yf0n {F}(s:state 64 F)dir buf packet:=exists hp ix,Yo s hp/\FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YaB s hp ix/\
forall b len,YZ ix b len ->w2n dir<=w2n b/\w2n b+len<=w2n buf/\YZu s dir buf packet b len.
Theorem Yf0o {F}(s:state 64 F)prior dir buf packet:YePM prior buf dir buf s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->w2n buf<=w2n packet ->Yf0n s dir buf packet.
Proof.
intros(hp&acc&ks&ns&ord&half&ix&H&A&FH&Hi&PB&GA&Base&AT&AS&GI&Width&Ready&Span&Sep)Name Low.
rewrite Name in GA;injection GA as<-.
assert(Protected:Y0T s hp dir(YZ ix)(YF2 YZm)).
{ apply(Y2G _ _ _ _ _ ks ns ord half).
apply(Y9e s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply Y8G;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists hp,ix;refine(conj H(conj GI(conj Width(conj Ready _)))).
pose proof(YaQ s hp ix Ready)as(BaseIx&_&Str&Live).
intros b len Seg;destruct(Span b len Seg)as(L&End).
destruct(Ycw s hp _ _ _ _ Live BaseIx Str b len Seg)as(B&Wide&Fit).
split;[exact L|split;[exact End|right]].
split;[exact B|split;[exact Wide|split;[left;lia|]]].
intros top Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split;[exact Fit|exists(YZ ix),(YF2 YZm);split;[exact Protected|]].
exists b,len;exact(conj Seg(conj(N.le_refl _)(N.le_refl _))).
Qed.
End Qb7d.
Module QNc.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qb7d Qas QbP Qcj Qb9 Qad.
Open Scope N_scope.
Definition YMQ {F}(s:state 64 F) (dir buf:word 64):=forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->w2n dir<=w2n b/\ w2n b+len<=w2n buf.
Lemma Yf0p {F}(s:state 64 F)dir buf hp ix:FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->(forall b len,YZ ix b len ->w2n dir<=w2n b/\ w2n b+len<=w2n buf) ->YMQ s dir buf.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Ya8 s hp h ix q(YaQ s hp ix Ready)(YaQ s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
Lemma Yf0q {F}(s:state 64 F)dir buf packet:Yf0n s dir buf packet ->YMQ s dir buf.
Proof.
intros(h&ix&H&Name&Width&Ready&Places);apply(Yf0p s dir buf h ix Name Ready).
intros b n Seg;destruct(Places b n Seg)as(L&End&_);auto.
Qed.
End QNc.
Module Qb7e.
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
Import Qbh Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QXL Qby QtL QeJ Qdi Qfh Qep Qa9 Qq7 Qayt QWi QVJ QIk QiG Q75.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:=YT1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>Y46 s hp dir parts records zones(w2n fence) /\
forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Theorem Yf0r {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->w2n msg+176<=w2n(Yaa(memory s)msg 152) ->w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)A K.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(more:=Yeao parts fence(w2n hp-w2n fence)).
destruct(Yeot s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,Ycx parts records zones p len ->Ycx more records zones p len).
{ intros p len R;exact(Yeat _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[apply(Yeou _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(Yeov s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qb7e.
Module Qb7f.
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
Import Qbh Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QXL Qby QtL QeJ Qfh Qep Qa9 Qq7 Qayt QWi QVJ Qb7e Qgh Qdi QfU QzZ Qatk Qatp Qdh Qys.
Lemma Yf0s {F}(s:state 64 F)hp dir parts records zones:YcM s hp dir parts records zones ->Yj s dir 24=Word(n2w 0) ->YcM s hp dir parts(fun _=>False)(fun _ _ _ _=>False).
Proof.
intros(H&Name&Low&Bounds&Index&Lists)Count.
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- destruct Index as[Empty|((keys&nodes&ord&half&pos&next&Apart&Ready&Nx&Twice&_) &_)].
+now left.
+pose proof(proj1(proj1 Ready))as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yj s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as<-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- constructor;intros;contradiction.
Qed.
Theorem Yf0t {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence packet bytes:YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n fence<=w2n packet ->Yj s dir 24=Word(n2w 0) ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Gap Count.
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall q len,Ycx parts records zones q len ->Ycx parts none empty q len).
{ intros q len(Cover&_);split;[exact Cover|split;intros;contradiction]. }
exists hp,parts,none,empty,old,fresh,index;do 18(split;[shelve|]).
{ intros p len S;left;pose proof(proj2 Reads index Name Ready p len S);lia. }
Unshelve. all:try assumption.
- exact(Yf0s s hp dir parts records zones Dir Count).
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[|exact(proj2 Reads)]|intros;contradiction].
intros p len[Q|[(R&_)|(ad&k&A&_)]];[exact(proj1 Reads p len(or_introl Q))|contradiction|contradiction].
Qed.
Theorem Yf0u {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->YFd s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj s dir 24=Word(n2w 0) ->w2n msg+176<=w2n(Yaa(memory s)msg 152) ->w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap Catalog Count.
exact(Yf0r s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Tables Own Gap(Yf0t s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qb7f.
Module QE4.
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
Import Qayr QaR QC7 QaW Qa9 QaQ Qbq QaH Qez Qar Qau0 Qep Qbd QaI QdB Qoh Qfd Qb9 QY Qcj Qbs Qq7 Q1i Qays Qayt Qayv Qauf QOE Qhz QkB QauO Qayw Qas QbA Qa3.
Definition YrD {F}(s:state 64 F)hp parts records zones ix:=YaB s hp ix/\ forall b len,YZ ix b len ->Ycx parts records zones b len.
Theorem Yf0v {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv ix:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcM u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,Ycz key 20 a ->exists base len,parts base len/\YB base len a) ->YrD u hp parts records zones ix ->exists top more rs zs,w2n hp<=w2n top<=w2n Yz/\Ypc hp parts records zones more rs zs/\
YcM z top dir more rs zs/\ YrD z top more rs zs ix.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand(Ready&Protect).
destruct(Yeb2 start en b u z hp dir parts records zones f vs cmd ls rt rv
M Base Root Target Look Build At Run Dir Al Bound Operand)as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|split]]].
- destruct Ready as(Low&Width&Stride&Contents);split;[exact Low|split;[exact Width|split;[exact Stride|]]].
apply(YfL u z hp top _ _ _(table_lanes ix)_ Contents(proj1 Grow)Width eq_refl(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros p n a Seg Cell;exact(Keep p n a(Protect p n Seg)Cell).
- intros p n Seg;apply(YXC hp parts records zones more rs zs p n(Protect p n Seg)
(proj2(Yde u hp ix p n Ready Seg))Step).
Qed.
End QE4.
Module Qb7g.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qay9 Q8G Qb7B Qb7C Qev Qas QBN QrI QpA Qay7 Qay8 Qay6 Qoh Qaq Qa3 Qcj QaI Qkm QbP Qbh Qae Qad.
Open Scope N_scope.
Import Qb7f QcC Qdh Qep QE4 QOG QC8 Qfp QY Qb7d Q6Y QU Qzn Qaw.
Theorem Yf0w {F}(s:state 64 F)prior dir buf hp parts records zones:YePM prior buf dir buf s ->YcM s hp dir parts records zones ->Yj s dir 24=Word(n2w 0) ->exists ix more,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\Yau ix=60/\
(forall b len,parts b len ->more b len) /\
YcM s hp dir more(fun _=>False)(fun _ _ _ _=>False) /\
YrD s hp more(fun _=>False)(fun _ _ _ _=>False)ix.
Proof.
intros(top&acc&ks&ns&ord&half&ix&H&A&FH&Hi&PB&GA&Base&AT&AS&GI&Width&Ready&Span&Sep)Dir Count.
destruct(Yf0s s hp dir parts records zones Dir Count)as(Hp&Name&Low&Bounds&Index&Lists).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
rewrite Name in GA;injection GA as<-.
pose(more:=fun b len=>parts b len \/YZ ix b len).
assert(Protected:Y0T s hp dir(YZ ix)(YF2 YZm)).
{ apply(Y2G _ _ _ _ _ ks ns ord half).
apply(Y9e s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply Y8G;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists ix,more;split;[exact GI|split;[exact Width|split;[intros;now left|split]]].
- split;[exact Hp|split;[exact Name|split;[exact Low|split]]].
+intros b n[Part|Seg];[exact(Bounds b n Part)|].
destruct(YaQ s hp ix Ready)as(B&_&Str&Live).
exact(Ycw s hp _ _ _ _ Live B Str b n Seg).
+split;[|constructor;intros;contradiction].
left;destruct Index as[(k&nd&o&h&Ly&Head&E&Min&Ak&An&Ao&End&Apart)|
((k&nd&o&h&pos&next&Apart&R&Nx&Twice&_) &_)].
*exists k,nd,o,h;split;[exact Ly|split;[exact Head|split;[exact E|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros p n[Part|Seg];[exact(Apart p n Part)|].
apply(Y8G(YZ ix)dir k nd o(2*h));[|exact Seg].
intros b len B c m C;apply(YJm s hp dir _ _ parts c m b len Protected);[|exact B].
apply(YV5 s hp dir parts(YF2 YZm)k nd o h c m);[left;auto 12|exact C].
*pose proof(proj1(proj1 R))as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yj s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as<-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- split;[exact Ready|intros b n Seg;split;[exists b,n;split;[now right|split;lia]|split;intros;contradiction]].
Qed.
End Qb7g.
Module QBn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qay9 Q8G Qb7B Qb7C Qev Qas QBN QrI QpA Qay7 Qay8 Qay6 Qoh Qaq Qa3 Qcj QaI Qkm QbP Qbh Qae Qad.
Open Scope N_scope.
Import Qb7f QcC Qdh Qep QE4 QOG QC8 Qfp QY Qb7d Q6Y QU Qzn Qaw Qb7g QjH QeJ QtL Qd8 QBG Qyc.
Definition YlE {F} X(s:state 64 F)dir packet hp parts records zones:=YCw X s dir packet hp parts records zones/\ exists ix,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD s hp parts records zones ix.
Theorem Yf0x {F}(s:state 64 F)prior bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw X s dir packet) ->YePM prior buf dir buf s ->Yj s dir 24=Word(n2w 0) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &origin&registry&regions&Inv&Ac&Private) &IX)Slab Count.
destruct(Yf0w s prior dir buf hp parts records zones Slab D Count)as(ix&more&Named&Size&Extend&Dir&Protected).
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall b len,Ycx parts records zones b len ->Ycx more none empty b len).
{ intros b len((p&m&P&L&U) &_);split;[exists p,m;auto|split;intros;contradiction]. }
split;[exact T|exists hp,more,none,empty,old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|split;[|exists ix;auto]].
+destruct Warm as(M&warm&Rows&Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R&P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;split;[intros ad Bad;contradiction|intros q m(ad&k&Bad&_);contradiction].
Qed.
Lemma Y9U {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw X s dir packet).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&Storage&_) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat Storage)|exact IX].
Qed.
End QBn.
Module Qb7h.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaus Qfn QaX QaK Qbr QiV Qar Qbo Qc0 QbF QaA QtD QbP QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.
Import Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI Qev QBn QE4.
Lemma YIM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yl t=Yl s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X t dir packet).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) & (origin&registry&regions&Before&Accounts&Private) &ix&Named&Width60&Live&Guard) &IX)].
assert(Move:forall h reg rs,Yc1 s h reg rs ->Yc1 t h reg rs).
{ intros h reg rs G;eapply YkI;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:YlE X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(YpB X origin s t hp registry regions packet Frame Before)|split;[change(Yjp(Yl t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(YaB(Yl t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YAN _ _ _ _ _ _) /\ _=>split;[|exact After]end.
all:try match goal with|- _/\ YAN _ _ _ _ _ _=>split;[exact Packet|eapply Yeb8;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yuc s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End Qb7h.
Module QzK.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qas QbP Qcj Qb9 Qac.
Definition YrA {F}(s t:state 64 F):=forall top item,Yo t top ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item)) ->YaB t top item ->exists hp,Yo s hp/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx item)) /\YaB s hp item.
Lemma Yf0y {F}(s t:state 64 F)hp top r:Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) ->YaB s hp r ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx r)) ->YaB t top r ->YrA s t.
Proof.
intros P A B C D h q _ N R;assert(q=r)by(apply(Ya8 t h top q r(YaQ t h q R)(YaQ t top r D));rewrite C in N;now injection N).
subst q;exists hp;auto.
Qed.
Lemma YDg {F}(s t:state 64 F):Yl t=Yl s ->YrA s t.
Proof.
intros E hp r H N R;exists hp;split;[change(Yo(Yl t)hp)in H;now rewrite E in H|split;[change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx r)))in N;now rewrite E in N|change(YaB(Yl t)hp r)in R;now rewrite E in R]].
Qed.
Lemma YEJ {F}(s t u:state 64 F):YrA s t ->YrA t u ->YrA s u.
Proof. intros A B h r H N R;destruct(B h r H N R)as(p&P&G&Ready);exact(A p r P G Ready). Qed.
End QzK.
Module Qb7i.
Import Base.
Import words.
Import panSem.
Import Qdh QpA QBN QzZ QEE Q22 QOG QC8 Qzn Qoh Qae.
Open Scope N_scope.
Definition Yf0z(P Q:word 64->N->Prop)b len:=P b len \/Q b len.
Theorem Yf10 {F}(s:state 64 F)hp dir P Q records extra az bz:YcM s hp dir P records az ->YcM s hp dir Q extra bz ->YcM s hp dir(Yf0z P Q)(fun p=>records p/\extra p)(YGT az bz).
Proof.
intros D E;pose proof(YezQ s hp dir P Q records extra az bz D E)as(H&Name&Low&PB&I&Lists).
destruct E as(_&_&_&QB&J&_).
set(vals:=fun p=>records p/\extra p).
pose proof(I:Y0T s hp dir P(Ye5U s P(fun _ p=>vals p)))as AI.
pose proof(J:Y0T s hp dir Q(Ye5U s Q(fun _ p=>extra p)))as AJ.
destruct(YJ6 _ _ _ _ _ AI)as(ks&ns&ord&half&AT).
split;[exact H|split;[exact Name|split;[exact Low|split]]].
- intros b len[B|B];auto.
- split.
+apply(Y2G _ _ _ _ _ ks ns ord half).
eapply Y9e;[exact AT|reflexivity|reflexivity|reflexivity|intros;reflexivity| |].
*apply Y8G;intros b len[B|B]c k S.
-- exact(YJm s hp dir _ _ _ c k b len AI(YV5 _ _ _ _ _ _ _ _ _ _ _ AT S)B).
-- exact(YJm s hp dir _ _ _ c k b len AJ(YV5 _ _ _ _ _ _ _ _ _ _ _ AT S)B).
*intros v V u Agree;exact(V s(fun _ _ _ _ _=>eq_refl)).
+destruct Lists as[L R C A Pairs Limit];constructor;try assumption.
*intros ad Known;destruct(R ad Known)as(b&n&B&Lo&Hi);exists b,n;split;[now left|auto].
*intros ad k b n Known Z;destruct(C ad k b n Known Z)as(x&m&B&Lo&Hi);exists x,m;split;[now left|auto].
Qed.
End Qb7i.
Module Qb7j.
Import Base Classical.
Import words.
Import panSem.
Import QEE QeJ QjH QBG Qdh QaI Qq7 Qd8 Qep Qzn QtL Qez QkS Qyc Qaq QQr Qae QY Qad.
Open Scope N_scope.
Import finite_map.
Import Qb7i QBn QE4 QbP Qas.
Theorem Yf11 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X hp privateParts privateRecords privateZones ix:YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCw X s dir packet) ->YcM s hp dir privateParts privateRecords privateZones ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YrD s hp privateParts privateRecords privateZones ix ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet).
Proof.
intros(T&h&parts&records&zones&old&fresh&index&H&Dir&B&Tx&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &origin&registry&R&Before&Accounts&Own) &IX)Private Named Size(Live&Guard).
pose proof(proj1 Private)as P;unfold Yo in H,P;rewrite H in P;injection P as<-.
set(rs:=fun p=>records p/\privateRecords p);set(zs:=YGT zones privateZones).
assert(Protect:forall b k,Ycx parts records zones b k ->Ycx(Yf0z parts privateParts)rs zs b k).
{ intros b k(C&A&Z);split;[destruct C as(q&m&Q&L&U);exists q,m;split;[now left|auto]|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v&size&Known&Lower&Upper)_];destruct(Z p j v size O Known);unfold YV;lia. }
assert(JoinDir:YcM s h dir(Yf0z parts privateParts)rs zs)by exact(Yf10 s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:Ywb dir rs zs floor).
{ destruct Floor as(Low&FloorRecord&Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q&len&Known&L&U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YAN s h(Yf0z parts privateParts)rs zs msg).
{ destruct Heat as(C&warm&W&Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(PeerLive&Tab);split;[exact PeerLive|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:Yk7 registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR&PZ);split;[intros p[O _];exact(PR p O)|].
intros b len(p&j& [O _] & (q&size&Z&Low&High) &_).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YV;lia. }
split;[exact T|exists h,(Yf0z parts privateParts),rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|split;[exists origin,registry,R;auto|exists ix]].
split;[exact Named|split;[exact Size|split;[exact Live|]]].
intros b len Seg;destruct(Guard b len Seg)as((p&m&Q&L&U) &RecordApart&ListApart).
split;[exists p,m;split;[now right|auto]|split].
+intros ad[_ Known];exact(RecordApart ad Known).
+intros ad k q cap[_ Known] [_(v&size&Z&StartQ&EndQ)].
destruct(ListApart ad k v size Known Z);unfold YV;lia.
Qed.
End Qb7j.
Module Qb7k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarV QNl Qbq QbQ QaW Qa9 Qas QbA Qa3 QZ Qaq QyJ QaQ.
Open Scope N_scope.
Import Parameters.
Import Qar Qev QeS QaI QbP Qbs Qk4 Qfh Ql7 Qdy Qarc Qae Qb37 QaP.
Definition builder_indices_apart ac st:=Yaw(YZ ac)st.
Lemma Yf12 ac st:builder_indices_apart ac st ->builder_indices_apart st ac.
Proof. intros A b n c k S T;specialize(A c k b n T S);unfold YV in*;tauto. Qed.
Lemma Yf13 {F}(s t:state 64 F)hp top a b a':YaB s hp b ->YaB t top a' ->Yx a'=Yx a ->
(a'=a \/w2n hp<=w2n(array_keys(table_arrays_at a'))) ->builder_indices_apart a b ->builder_indices_apart a' b.
Proof.
intros R A Addr Rel Before base len p k S P.
destruct(Yeoz t hp top a a' base len A Addr Rel S)as[Old|New];[exact(Before base len p k Old P)|].
destruct(Yde s hp b p k R P);right;lia.
Qed.
End Qb7k.
Module Qb7l.
Import QzK.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import Qb7W QSn Qb3m Qbd QDs Qoy Qb7X QNc QBn Qb7j Qb7k Qby Qaxl Qjs.
Definition Yf14 {F}(s:state 64 F)dst:=forall hp ix r,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->YaB s hp r ->Yx r=dst ->builder_indices_apart r ix.
Theorem Yf15 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgY s t X in mapped s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yx r=dst ->forall c k,YZ r c k ->X c k) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yh6 s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YMQ s dir buf ->Yf14 s dst ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet) /\
YrA s t/\ YMQ t dir buf/\Yf14 t dst/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yf0c s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YerF s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(Yf0b s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item0&Named&Width60&Ready60&Guard) &IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybn s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya8 s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yx item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yar _ _(proj1 accounts_key_preserved)(Yi guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item0))).
{ rewrite(Yar _ _(proj1 storage_index_global_closed)(Yi guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item0).
{ destruct Ready60 as(Base&Wi&Wide&Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(Yhi _ _ _ _ _ _ Live Base Wide b len Seg)as(L&Size0&End).
apply(Ykr s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(Yfk(YZ item0)r)(Yf12 r item0 Separated)b len Seg). }
split;[|split;[exact(Yf0y s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(Yf0p t dir buf top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(Yf11 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(Yps s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yezq s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(Yezr X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Ykr s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(Yfk(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Ya8 t h top ix' item0(YaQ t h ix' ReadyI)(YaQ t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Ya8 t h top r' q(YaQ t h r' ReadyR)(YaQ t top q New));congruence).
subst ix' r';exact(Yf13 s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold Yaa;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&TF&_);unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qb7l.
Module Qb7m.
Import QzK.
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
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import Qb7W QSn Qb3m Qbd QDs Qoy Qb7X QnK Qb7l QNc QBn Qb7h Qby.
Lemma Yf16 {F}(s t:state 64 F)dir buf:Yl t=Yl s ->YMQ s dir buf ->YMQ t dir buf.
Proof. intros E Old h r P N R;apply(Old h r);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx r)))in N;now rewrite E in N|change(YaB(Yl t)h r)in R;now rewrite E in R]. Qed.
Lemma Yf17 {F}(s t:state 64 F)dst:Yl t=Yl s ->Yf14 s dst ->Yf14 t dst.
Proof. intros E Old h ix r P N A B Id;apply(Old h ix r);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)))in N;now rewrite E in N|change(YaB(Yl t)h ix)in A;now rewrite E in A|change(YaB(Yl t)h r)in B;now rewrite E in B|exact Id]. Qed.
Theorem Yf18 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->YMQ s dir buf ->Yf14 s(Yaa(memory s)bs 72) ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YrA s t/\YMQ t dir buf/\Yf14 t(Yaa(memory t)bs 72) /\Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y,(forall b len,X b len ->Y b len) /\YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet) /\
forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->forall b len,YZ r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h&os&fs&ws&_&_&_&BL&TL&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoV s t bs(Yx q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yo en h ->YaB en h r ->Yx r=Yx q ->forall b len,YZ r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yo(Yl en)hp)in P;now rewrite Entry in P|change(YaB(Yl en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:Yaa(memory s)bs 72=Yx q)by(change(theWord(Yj s bs(record_offset YaF))=Yx q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(Yf15 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(Yf16 s en dir buf Entry Span)(Yf17 s en _ Entry Away)Body)as(FinalIx&Origin&SpanF&ApartF&ReadF).
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(Yf0c en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)as(Final&W&top&row&Hp&R&Id&All).
set(Y:=YgY en fin X)in*.
assert(Cell:Yj fin bs 72=Yj en bs 72).
{ unfold Yj;apply(W bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:Yaa(memory t)bs 72=Yx q).
{ change(Yaa(memory(Yl t))bs 72=Yx q);rewrite Exit;unfold Yaa;change(theWord(Yj fin bs 72)=Yx q);rewrite Cell;change(theWord(Yj en bs(record_offset YaF))=Yx q);rewrite D;reflexivity. }
split;[exact(YEJ s en t(YDg s en Entry)(YEJ en fin t Origin(YDg fin t Exit)))|].
split;[exact(Yf16 fin t dir buf Exit SpanF)|split;[rewrite BindT;exact(Yf17 fin t _ Exit ApartF)|split]].
- change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YIM fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:YaB fin hp r)by(change(YaB(Yl t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yj fin bs 72=Word(Yx r))by(change(Yj(Yl t)bs 72=Word(Yx r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Ya8 fin hp top r row(YaQ fin hp r Rf)(YaQ fin top row R));change(Yj en bs 72=Word(Yx q))in D;congruence).
subst r;exact All.
Qed.
End Qb7m.
Module Qb7n.
Import QzK Qar QaV Qgs Qai QfD QZ Qha Qg3.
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
Import QHq Qcj Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qb3Q Qb75 QjH QBG QpA Qdh Qb7J Qd8 Qb76 Qb74 Qpr QrI Qb7V QNc Qb7j QBn Qby Qaxl QbP Qjs Qa3.
Theorem Yf19 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->YdP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X en dir packet) ->YMQ en dir buf ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YdP last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X last dir packet) /\ YrA en last/\ YMQ last dir buf/\Yaa(memory last)tx 40=Yaa(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(Yf0a input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(Yeg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YeqR input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yhw after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yar _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:Ywb dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YjW en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yar _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base&W&Wide&Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;pose proof(Slab b len Seg);pose proof(Yhi _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD&_);apply Keep;unfold YB in C;lia. }
split;[|split;[exact(Yf0y en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(Yf11 last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Yps en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:Yezq en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(Yf0I X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yezr X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YB in C;lia.
- exact(Yf0p last dir buf next item NamedT Ret(Span hp item H Named Ready60)).
- unfold Yaa;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h&os0&fs0&ws0&Ptr&A&Lim&BT&TF&FM&MF&FP&_);unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb7n.
Module Qb7o.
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
Import Qlg Qany Qane Qu7 Qff Qbs QeS Qfx Qad Qae.
Theorem Yf1A input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first bs pl rows n bo arr lo buf hp,reached QG.entry_call start YaV b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)first/\Yl first=Yl b/\
(first=sys \/Y2L YkW b YoZ first sys) /\
sourceBase<=w2n bs/\FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\YFH first bs pl rows n bo arr/\
w2n YG<=w2n bs/\w2n(YE bs)+64<=w2n arr+128/\
initialized_builder_tables first lo buf YvS/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
88<=w2n lo/\sourceBase<=w2n lo/\Yo first hp/\w2n buf+64<=w2n hp<=w2n Yz.
Proof.
intros D start Sys Cut U P.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)as M.
destruct(YczG input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&At&First&Same&Which&J&W&Key&Hb&Block&Builders).
pose proof(Yn _ _ _ _ _ _ At First)as Root.
pose proof(YczP b first hdr bs pl rows n bo arr Same W Block Key Hb(YmG input ctxt s0 k first _ first D Root(reached_root _ _))J Builders)as Prepared.
destruct(Ydv5 input ctxt s0 k sys lower D Sys Cut U P)as(b0&top&ws&wslo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YfH start b b0(proj1 M)At Site)as<-.
destruct Layout as(_&_&Front&Early&_&Ws&_&Base&_);destruct W as(_&B&_&_&Rlo&Rend&_).
rewrite B in Base;injection Base as<-;pose proof(proj1 O)as Before.
pose proof(proj1(proj2 Block))as BsKey;destruct Builders as(lo&buf&hp&Earlier&Ptr&Al&Size&Buf&Built).
destruct J as(h&key&log&rec&tab&_&_&_&_&_&_&_&Sep&_).
exists b,first,bs,pl,rows,n,bo,arr,lo,buf,hp;refine(conj At(conj First(conj Same(conj Which(conj _(conj _(conj Prepared(conj _(conj _(conj Built(conj Buf(conj _(conj _(conj Ptr Size))))))))))))));try lia.
change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B.
Qed.
End Qb7o.
Module Qb7p.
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
Import Qlg Qany Qane Qu7 Qff Qbs QeS Qfx Qad Qae QbN QH0 QHJ QHw Qck Qb7o.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Import QIj Qc1 Qdm.
Definition Yf1B {F}(start first:state 64 F)lower lo buf:=YePd sys_body first first lo buf(strlit "process_message_call") \/
(exists previous,lower=previous+1/\YePx start first lower lo buf).
Theorem Yf1C input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists b first lo buf,reached QG.entry_call start YaV b/\reached YaV b sys_body first/\
Yl first=Yl b/\(first=sys \/Y2L YkW b YoZ first sys) /\
initialized_builder_tables first lo buf YvS/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
sourceBase<=w2n lo/\(exists hp,Yo first hp/\w2n buf+64<=w2n hp<=w2n Yz) /\
forall fin rv,lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->Yf1B start first lower lo buf ->exists before last,reached sys_body first Yfb before/\
evaluate(Yfb,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\YFU first lo buf before.
Proof.
intros D start Sys Cut U P.
destruct(Yf1A input ctxt s0 k sys lower D Sys Cut U P)as(b&first&bs&pl&rows&n&bo&arr&lo&buf&hp&At&First&Same&Which&Low&Bs&Prepared&Front&Key&Builder&Buf&Lo&BaseLo&H&Size).
pose proof(Yn _ _ _ _ _ _ At First)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Init:YFU first lo buf first).
{ split;[exact(path_mapped _ _ _ _ M Root)|split;[reflexivity|split;[intros a _ _;reflexivity|exists hp;split;[exact H|lia]]]]. }
exists b,first,lo,buf;refine(conj At(conj First(conj Same(conj Which(conj Builder(conj Buf(conj BaseLo(conj(ex_intro _ hp(conj H Size))_)))))))).
intros fin rv Time Run[Msg|(prev& -> &Sites)].
- exact(YePs input ctxt s0 k first fin lower bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Msg).
- exact(YeQ4 input ctxt s0 k first fin prev bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Sites).
Qed.
End Qb7p.
