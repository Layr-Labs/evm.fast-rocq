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

Module Qb63.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs Qayp Qayq Qayr QN1 QhV Q1x Qays QfP.
Theorem YeyX {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
Y7 u bs tx msg fence first owns ->Yys u bs pl rows n bo arr tx log buf pivot dir floor packet bytes ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
(forall cell,104<=w2n cell ->w2n cell+8<=floor ->memory z cell=memory u cell) /\ Yoa u z tx.
Proof.
intros M Base Root Target Look Build Scan At Run Tables Cat Rx Capture Retained.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst YsO));apply in_map_iff;exists(f,cmd);auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(Yeau x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
}
assert(Keep:forall cell,((104<=w2n cell/\w2n cell+8<=floor) \/Yeaw u tx cell) ->memory z cell=memory u cell).
{ intros cell Choice;refine(Yeaj start en b u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Names Look Build Here Run Tables _ Operand).
destruct Choice as[(Low&End)|Header];[exact(Yeat u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Low End)|exact(Yeax u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Header)]. }
split;[intros cell Low End;apply Keep;auto|split].
- unfold Yj;apply Keep;right;left;reflexivity.
- intros aw off0 off Occ;unfold Yj;apply Keep;right;right;exists aw,off;auto.
Qed.
End Qb63.

Module Qb64.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF.
Definition YeyY:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=Yv7 YeyY f||Yv7(map fst YsO)f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>Yv7 scan_readers f||account_scan_writer f)YdC=true.
Proof. vm_compute;reflexivity. Qed.
End Qb64.

Module Qb65.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs Qayp Qayq Qayr QN1 QhV Q1x Qays QfP QfH Qb3I QeH Qty QauS QbR Qayt Qah Qic QiC Qn6 Qem.
Theorem YeyZ {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
registered_scan_tables u bs pl rows n bo arr tx log buf pivot dir floor packet bytes msg fence first owns ->Yby u msg ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
Yby z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Init Stable Rx Capture Retained.
pose proof(proj1 Init)as Tables.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst YsO));apply in_map_iff;exists(f,cmd);auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(Yeau x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
}
destruct Init as(_&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Tables as(h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More).
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
pose proof(Yeb7 u tx hp old fresh _ parts records zones Tr G Sep Operand)as Addr.
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(lia)Addr)
as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Key:keeps_key(Yag false)YeEZ cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(R:forall q,List.In q ws ->Ybe u hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeq3 u z msg hp top index ws Stable H ltac:(lia)(proj1 Grow)Name(Yap _ _ vector_index_closed(cmd,u)Code Key _ _ Run)Ready Warm R Dom Byte _ _ _).
- intros a C;exact(Keep msg 176 a(proj1 Heat)C).
- intros p k a Seg C;exact(Keep p k a(Safe p k Seg)C).
- intros r I p k a Seg C;exact(Keep p k a(Yeb3 u hp parts records zones msg Heat ws Warm R r I p k Seg)C).
Qed.
End Qb65.

Module Qb66.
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
Import Qb35 Qb34 QlS QfH.
Lemma YnK {F}(s t:state 64 F)msg:
Yl t=Yl s ->Yby s msg ->Yby t msg.
Proof.
intros Frame S hp ix H N R b k Seg.
assert(To:forall h r,YaB t h r ->YaB s h r).
{ intros h r(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfF t s h h _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _);
[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))]. }
assert(B:Yo s hp)by(change(Yo(Yl s)hp);rewrite<-Frame;exact H).
assert(G:FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)))by(change(FLOOKUP(globals(Yl s))(Yag false)=Some(ValWord(Yx ix)));rewrite<-Frame;exact N).
destruct(S hp ix B G(To _ _ R)b k Seg)as(M&A);split;[exact M|].
intros warm r p len Bind I(L&W&Wide&Live)Piece.
apply(A warm r p len);[|exact I| |exact Piece].
- change(List.Forall2(YaR(Yl s)msg)message_access_rows warm);rewrite<-Frame;exact Bind.
- split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yly t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _);
[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))].
Qed.
End Qb66.

Module Qjz.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QbG QGO QiC.

Definition YdN {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 ->(word 64->N->Prop)->(word 64->Prop)->YAi->Prop):=
Y7 s bs tx msg fence first owns/\YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>(Ycw parts records zones packet bytes/\YAC s hp parts records zones msg) /\extra hp parts records zones).
Lemma Yei {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&_) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 18(split;[assumption|]);exact IX.
Qed.
End Qjz.

Module QVx.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR.
Theorem Yeya {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QVx.

Module QLv.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QbG QGO Qjz.
Definition YwN {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):=
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>forall b len,Yeo s hp dir parts records zones b len ->X b len:Prop).
Lemma Yeyb {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop)hp:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yo s hp ->
(forall parts records zones,YcM s hp dir parts records zones ->
forall b len,Yeo s hp dir parts records zones b len ->X b len) ->
YwN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(T&h&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q&Heat&IX)Ptr Cover.
unfold Yo in A,Ptr;rewrite Ptr in A;injection A as<-.
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat(Cover _ _ _ B))|exact IX].
Qed.

Theorem Yeyc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):
mapped s ->YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
Yjr s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->
YwN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X.
Proof.
intros M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)H Stop Al Span Cover IxCover G Dom Byte Keep.
destruct Heat0 as(Packet&Heat).
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yh9 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&n' &O&Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold Yh9;tauto. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcM t top dir parts records zones).
{ eapply(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a Word;exact(Keep b k a(DirCover b k Piece)Word). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YAC t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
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
- split;[exact(conj Packet HeatT)|].
intros b len Piece;apply DirCover;apply(Ywn s t hp top dir parts parts records zones Dir);[|exact Piece].
intros b0 k Q a C;exact(Keep b0 k a(DirCover b0 k Q)C).
Qed.
End QLv.

Module Qb67.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QbG QGO QaQ Q1x Qb3I QfH.
Theorem Yeyd {F}(s t:state 64 F)bs tx msg fence first owns X:
Y7 s bs tx msg fence first owns ->Yjr s bs tx msg owns X ->
(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->Yoa s t tx.
Proof.
intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&Block&Rows&Warm&Group&_)Cover Keep.
assert(Read:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Rows Warm Group a C)as(b&n&O&W);exact(Keep b n a O W). }
split;[unfold Yj;apply Read;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybl s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yj s tx 16=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;auto).
pose proof(YcA s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yj;apply Read;right;right;right;exists q,(Yx q),88;split;[exact Member|split;[exact Seg|]].
assert(off+8<=88)by(cbn in I;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yeye {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)X:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->Yo s hp ->w2n hp<=w2n top ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->Yjr s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->Yby t msg.
Proof.
intros owns(Rt&h&parts&records&zones&old&fresh&index&Ph&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Rest)S H Grow Nt Dom Byte Cover Ix Keep.
destruct Rt as(h0&os&fs&ws&P0&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&More).
unfold Yo in H,Ph,P0;rewrite H in Ph,P0;injection Ph as<-;injection P0 as<-.
assert(Read:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Br Trow Warm Gr a C)as(b&k&O&W);exact(Keep b k a O W). }
refine(Yeq3 s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a W;apply Read;right;right;left;exact W.
- intros b k a Seg W;apply(Keep b k a(Ix index Name Ready b k Seg)W).
- intros r I b k a Seg W;apply Read;right;right;right;exists r,b,k;exact(conj(in_or_app _ _ _(or_intror I))(conj Seg W)).
Qed.
End Qb67.

Module Qb68.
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
Import QAz QfZ Qbd.
Theorem Yeyf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv:
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in
List.In spec(block_rows++[YaF]) ->Yj s bs(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->mapped s ->
Y7 s bs tx msg fence first owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
Yoa s t tx/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros base owns InSpec Field T K V M Tables Run.
pose proof(Yp3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct(Ybl s bs _ _ spec Old InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Ykj s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(Yfg _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybl s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yj s tx 16=Word(Yx r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:Yx q<>Yx r).
{ intro E;rewrite Eq in Unique;repeat rewrite<-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fs++ws))(Yx q)Unique).
rewrite<-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YZ r(Yx r)88)by(left;auto).
destruct(YcA s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yj;eapply(Ykj s t hp q key val rv Ready H Max M T K V Run(Yx r)88 _ Low Len Hi(proj1(Yfg _ _)Apart _ _ Seg)).
unfold YB;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb68.

Module QxP.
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
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb68 Q1x.
Definition YfM(owns:word 64->N->Prop)(lo:N)(bs arr buf a:word 64):=
lo<=w2n a/\88<=w2n a/\(w2n a+8<=w2n bs \/w2n a+8<=w2n arr+128) /\
(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) /\exists b k,owns b k/\YB b k a.
Definition YmK {F}(s t:state 64 F)tx(wanted:word 64->Prop):=
Yoa s t tx/\forall a,wanted a ->memory t a=memory s a.
Lemma YGS {F}(s t:state 64 F)tx wanted:
Yl t=Yl s ->YmK s t tx wanted.
Proof.
intros E;split;[split|];[exact(f_equal(fun z=>Yj z tx 16)E)|intros q _ off _;exact(f_equal(fun z=>Yj z q off)E)|intros a _;exact(f_equal(fun z=>memory z a)E)].
Qed.
Lemma Yvj {F}(s u t:state 64 F)tx wanted:
YmK s u tx wanted ->YmK u t tx wanted ->YmK s t tx wanted.
Proof.
intros((A&B) &W)((C&D) &V);split;[split|];[exact(eq_trans C A)|intros q Q off I;exact(eq_trans(D q(eq_trans A Q)off I)(B q Q off I))|intros a I;exact(eq_trans(V a I)(W a I))].
Qed.
End QxP.

Module Qb69.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Theorem Yeyg {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YgP s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YU b n buf 64) ->YDR s hp buf X ->
Y7 s bs tx msg fence first region ->Yjr s bs tx msg region X ->
evaluate(YgP,s)=(Some(panSem.Return ret),t) ->
YeO2 hp buf X t/\Y7 t bs tx msg fence first region/\Yb8 X s t.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run.
assert(Entry:YeO2 hp buf X s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Live)))).
destruct(YeO7 initial YgP s hp buf X M Base Root Bounds Away Buf End Align Low s t ret(reached_root _ _)K Entry Run)
as(Final&Words).
split;[exact Final|split;[|exact Words]].
destruct Final as(top&P&A&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);pose proof(YP _ _(proj1 M)_ _ Root)as C.
refine(Yeya s t bs tx msg fence first hp top region Tables H P A Grow
(Yap _ _(proj1 Qfg.block_pointer_after_init)(YgP,s)C(proj1 storage_alloc_globals)_ _ Run)
(Yap _ _(proj1 message_transaction_pointer)(YgP,s)C(proj2 storage_alloc_globals)_ _ Run)D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b&n&O&W);exact(Words b n a O W).
Qed.
End Qb69.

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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k YNa)(functions guestAst) &&keeps_key k YNa YgP)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End Qb6A.

Module Qb6B.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
End Qb6B.

Module Qb6C.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qaxh QaZ Qaxg Qpq QPP Qas.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import QaO Q5H QjD Qb6A QW2 Qpv QPP QaJT QcN QJn QX4 Qkk Qb2 QyQ QsC Q4i QarL.
Theorem Yeyh {F}(s t:state 64 F)hp R out l idx frame ret:
Y6g s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->w2n a+8<=w2n hp/\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return ret),t) ->
Ye5Z s t 40 frame ret.
Proof.
intros(Below&Data&Disj&Formed&Ro&H&Al&Limit)Rl M L I W Apart Run.
destruct(Formed l Rl)as(data&used&slots&Sl).
pose proof Sl as(Vec&Used&Slots&Width&Before&Header&Buffer).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(Lb&Lw&Lh);destruct(Below data(slots*40)Rd)as(Db&Dw&Dh).
apply(Ye22 s t l data hp used slots 40 frame idx ret M H Limit L W I);[|exact Run].
split;[exact Vec|split;[exact Used|split;[exact Slots|split;[lia|split;[lia|]]]]].
intros a Cell;destruct(Apart a Cell)as(Old&Diff);split;[exact Old|split;[exact(Diff data(slots*40)Rd)|]].
intros off In ->;pose proof(Diff l 24 Rl)as D;assert(off<=16)by(cbn in In;lia).
rewrite Yq in D by(pose proof(w2n_lt hp);lia);lia.
Qed.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qaxh QaZ Qaxg Qpq QPP Qas Qas6 Qas5 QaO Q4i Qax QjD QdT QbL Quz QarL Q2b QvF QaH.


Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
Local Definition tail_member f:=existsb(fun k=>bool_decide(k=f))tail_names.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qaxh QaZ Qaxg Qpq QPP Qas Qas6 Qas5 QaO Q4i Qax QjD QdT QbL Quz QarL Q2b QvF QaH QcU QcG QcY Qdx Qeq QlC Qb6D Qb6E QW2 Qoh QdV QaI QsC Qaw9.
Local Definition Yeyi(p:prog 64):=match p with
|DecCall l One f[Const w]_=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24)
|_=>false end.
Local Example tail_floor_checks:YCI after_ensure=true/\
forallb(YaG Yeyi QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qb6F.

Module Qb6G.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qb6B Qb6C Qb6F Qje QyQ QdV QAy QaO Qpq Qas Qah.
Definition Yeyj {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi):heap_assertion.
Proof.
set(read:=fun a=>exists b n,Yeo s hp tab parts records zones b n/\YB b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf QPP Qoh Qib Qdo QaS QpK Qte.



Import Q7Q Qpv.
Open Scope N_scope.
Theorem Yeyk {F} X(s0 s t:state 64 F)rows heap R out rv:
Yfd X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,w2n heap+24<=w2n data/\rv=ValWord heap/\w2n heap<=w2n hp/\Yfd X s0 t hp rows(Y9S R heap data)out/\
Y9S R heap data heap 24/\(forall b len,R b len ->Y9S R heap data b len).
Proof.
intros(State&Below&Data&Disj&Formed&Ro&Hp&Al&Limit)M Floor Esz Cap Run.
destruct(YeNK X s0 s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data&hp& -> &Ht&Bnd&State' &Below' &Data' &Rh&Head&Al').
destruct(Ye4l s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia)ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2&stop2&_&_&_&_&New).
destruct(Below out 96 Ro)as(_&_&O3).
pose proof(w2n_lt Yz)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[exact Head|];split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(YeJT R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> &_)|(_&Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3).
apply(YeJX s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(YdKw s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite YeJP by hcw In;cbn in In;lia|exact Run].
Qed.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf QPP Qib Qdo QaS QpK Qte.



Import Q7Q Qpv Qaxa Ql2 Qb6H Qoh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yeyl {F} X(s0 s u:state 64 F)rows rec0 r heap R out key base len:
let tab:=Yx r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
YoP tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(Qas.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->(forall c k,YZ r c k ->YU base len c k) ->
evaluate(YeJx,s)=(None,u) ->
exists stop R1 r1,(forall a,YB base len a ->memory u a=memory s a) /\(forall b k,R1 b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop/\(forall b len,R b len ->R1 b len) /\Yx r1=tab/\Yfd X s0 u stop(Y3G rows rec0 r1)R1 out/\
R1 heap 24/\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Low Width End Diff Run.
unfold YeJx in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(Yq6 _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yfd X s0 en1 heap rows R out)by(apply(Yqt X s0 s);[reflexivity|exact Inv]).
destruct(Yeyk X s0 en1 u4 rows heap R out val Ie Me(YeNG X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)
as(data&hp&DataAbove& -> &Grow&Inv1&Rh&Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in*.
assert(Iw:Yfd X s0 w hp rows(Y9S R heap data)out)by(apply(Yqt X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yor by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yor by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YxK).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yor by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&_&_&_&_&C4&_).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(FirstKeep:forall a,YB base len a ->memory w a=memory s a).
{ intros a C;destruct(proj2 Ie)as(_&_&_&_&_&P&_&Hi).
exact(YdKw en1 u4 heap _ a Me P Hi ltac:(unfold YB in C;lia)Body). }
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeK1 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yfd X s0 en2 hp rows(Y9S R heap data)out)by(apply(Yqt X s0 w);[reflexivity|exact Iw]).
destruct(YeNS X s0 en2 z hp rows(Y9S R heap data)out rec0 r key heap v Ie2 H0(YeN8 _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Grow2&Addr&Inv2).
exists stop,(Y9S R heap data),r1;split.
- intros a C;transitivity(memory w a);[|exact(FirstKeep a C)].
destruct(proj2 Ie2)as(_&_&_&_&_&P&_&Hi).
destruct(proj1(proj1(proj1 Ie2))rec0 r H0)as(_&_& (_&Ready&_) &_).
apply(Ykj en2 z hp r key heap v(proj1 Ready)P Hi Me2 eq_refl eq_refl eq_refl Body2 base len a Low Width ltac:(lia));[|exact C].
apply(proj1(Yfg(fun c k=>c=base/\k=len)r));[intros c k x n[-> ->]In;exact(Diff x n In)|auto].
- split;[intros b k[Old|[[->_]|[->_]]];auto;right;lia|].
split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
+apply(Yqt X s0 z);[reflexivity|exact Inv2].
+exact Lw.
+exact Ow.
Qed.
End Qb6I.

Module Qb6J.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Q4i Qfd Qam QJ Qaf.
Import list.
Import QarL QdL Qaag QarM Qbf Qas5 QW2 Qb6D Qpv.
Theorem Yeym {F}(s t:state 64 F)hp R out l idx frame payload ret:
Y6g s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall a,cells frame a ->w2n a+8<=w2n hp/\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(storage_upsert,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Inv Part M L I Value Ty Apart Run a Own.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&slot&z&fin&Args&Look&Enter&Push&Post&Write&End&_).
change(extra.OPT_MMAP(eval s)[loc "l";Const(n2w 40);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,I in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Push with evaluate(_,?u)=_=>set(en:=u)in*end.
assert(Ie:Y6g en hp R out)by exact Inv.
destruct(Yeyh en z hp R out l idx frame slot Ie Part M eq_refl eq_refl eq_refl Apart Push)as(ptr& -> &Fit&Keeps).
destruct(Keeps a Own)as(Away&Prior).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory fin a).
transitivity(memory z a);[|exact Prior].
eapply(Ye5e _ fin ptr(strlit "new_value")payload ret(YaS _ _ _)_ Ty Fit Write a Away).
Unshelve. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf QPP Qoh Qib Qdo QaS QpK Qte.



Import Q7Q Qpv Qaxa Ql2 Qb6I Qb6J Qaxg Qas5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yeyn {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret base len a:
let tab:=Yx r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
YoP tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(Qas.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->YB base len a ->
(forall c k,YZ r c k ->YU base len c k) ->(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(YT3,s)=(Some(panSem.Return ret),z) ->
memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I V Shp Rel Low Width End Cell Diff Apart Run.
assert(Old:w2n a+8<=w2n heap)by(unfold YB in Cell;lia).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfd X s0 en heap rows R out)by(apply(Yqt X s0 s);[reflexivity|exact Inv]).
pose proof(Yyj en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YxK).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yor by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(Yqt X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yor by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YxK).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite Yor by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaD YeJz YeK0 _ _ _ eq_refl Run2)as(u3&Choice&Up).
unfold YeJz in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.Q0I.loc]in Choice.
destruct(YLz en z1 val Get)as[Missing|(st&v&_&_&Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3&_&_&_&_&_&C3&_).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(Yeyl X s0 s2 u3 rows rec0 r heap R out key base len I2 H0 M2 T2 K2 Rel Low Width End Diff Choice)
as(stop1&R1&r1&Kept&Fresh&Grow1&Incl1&Addr1&I3&Rh&Lu3&Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
transitivity(memory u3 a).
+refine(Yeym u3 u2 stop1 R1 out heap idx(YiB a(memory s a))nv ret(proj2 I3)Rh M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros x E;change(x=a)in E;subst x;split;[lia|intros b k B;destruct(Fresh b k B)as[P|P];[exact(Apart b k P)|left;lia]].
+rewrite(Kept a Cell);exact(f_equal(fun st=>memory st a)F2).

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
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Ysv en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YeJe en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YND en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Yfd X s0 s3 heap rows R out)by(apply(Yqt X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YxK).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yor,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yor,Os2 by discriminate;exact V).
assert(Same:memory s3 a=memory s a)by exact(f_equal(fun st=>memory st a)F2).
transitivity(memory s3 a);[|exact Same].
refine(Yeym s3 u2 heap R out x idx(YiB a(memory s a))nv ret(proj2 I3)Rx M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros y E;change(y=a)in E;subst y;exact(conj Old Apart).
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
Import alignment.
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qaxh QaZ Qaxg Qpq QPP Qas Qb6K.
Theorem Yeyo {F} X(s0 s t:state 64 F)hp rows R out ad r slot idx nv ret base len a:
mapped s ->Yfd X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->
Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Ycy slot 32 a ->exists b n,X b n/\YB b n a) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->YB base len a ->
(forall c k,YZ r c k ->YU base len c k) ->
(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Inv Hr Ad Slot Index Value Shape Query Low Width Bound Cell Diff Apart Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv&last&Read&Rest& ->).
pose proof Inv as(((Rows&_) &_&Frozen) &_);destruct(Rows ad r Hr)as(Field&InDom&_).
cbn[ProofBatch0071.Q0I.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as<-.
set(u:=set_var(strlit "t")(Val(Word(Yx r)))s)in*.
assert(Iu:Yfd X s0 u hp rows R out)by exact(Yqt X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yx r))by(unfold u,Ya;apply YxK).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Yor by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Yor by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Yor by discriminate;exact Value).
pose proof(YeO0 X s0 u hp rows R out ad r slot Iu Hr Query)as Key.
exact(Yeyn X s0 u last rows ad r hp R out slot idx nv ret base len a Iu Hr M T K I V Shape Key Low Width Bound Cell Diff Apart Rest).
Qed.
End Qb6L.

Module Qb6M.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qb6B Qb6C Qb6F Qje QyQ QdV QAy QaO Qpq Qas Qah Qb6G Qb6L.
End Qb6M.

Module Qb6N.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qab QA2 Qast Qasu QG Qb2 Qaq QnQ QyQ Qdf QatE QatY Qzz Qn9 Qhv Qatj.
Theorem Yeyp {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y43 s ->
Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yz ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
Yno s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) ->
(forall caller key,reached Y43 s YXg caller ->Ya caller(strlit "addr")key ->
w2n key+20<=dimword 64/\forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->
evaluate(Y43,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad/\exists end_fields hp fresh,Yo t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yz/\
Yno t hp accounts 20 24(Ypf segments ad end_fields) (fun _ p=>Y8Q records ad p) /\account_list_catalog t hp(Ypf segments ad end_fields)(Y8Q records ad)(YeBG zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yj t ad 16=Word l/\forall k b len,fresh k b len ->w2n l<=w2n b) /\Y6I s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye5J s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&At&Publish&Exit&Mc&AdC&Hc&S1&S2&L1&D1&L2&D2&L3&D3&Before&New).
destruct(Ye5M caller fin rv(proj1 Mc)Publish)as(tab&key&Table&Key).
destruct accounts_key_preserved as(Entries&Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yak _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as<-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Ye5Q s caller ad stop accounts 20 24 3 segments(fun _ p=>records p)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Ye65 caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as(Lists&Range&Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(YeAo s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S)_).
intros b len x Own Cell;apply Before;unfold YB in Cell;specialize(Bounds b len Own);lia. }
pose proof(YeBH caller ad stop segments records zones _ OldLists(fun b len Own=>proj2(proj2(Bounds b len Own)))ltac:(lia)Lists Range Apart)as Added.
assert(Wider:Yno caller stop accounts 20 24(Ypf segments ad stop)(fun _ p=>Y8Q records ad p)).
{ destruct Index as[E|(Layout&Values)];[left;exact E|right;split;[exact Layout|]].
refine(Ybmc caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit&Covered).
assert(Space:forall b len,Ypf segments ad stop b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(YeA4 caller fin ad stop accounts key rv(fun _ p=>Y8Q records ad p) (Ypf segments ad stop)Mc Hc
(YeA6 start caller stop M Base(Yn _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key Wider ltac:(intros;left;reflexivity)Space
ltac:(intros a W;destruct(Covered a W)as(b&len&B&Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)
as(Result&hp&Ptr&Align&Room&Next&Values&Resident&Kept).
assert(Final:Y6I caller t(Ypf segments ad stop)).
{ intros b len x Own Cell;change(memory(Yl t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(Ye63 l1 l2 l3 d1 d2 d3);split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(Yno(Yl t)hp accounts 20 24(Ypf segments ad stop)(fun _ p=>Y8Q records ad p));rewrite Exit;exact Next|split].
- eapply YeAo;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. split.
+exists l1;split.
*unfold Yj;rewrite(Final ad(w2n stop-w2n ad)_(or_intror(conj eq_refl eq_refl)))by(unfold YB;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia).
destruct(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))as(_&_&Bal&_);exact(proj1(proj2(proj1 Bal))).
*intros[]b len[[->_]|[->_]];lia.
+intros b len a OldSeg Cell;rewrite(Final b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YB in Cell;lia.
Qed.
End Qb6N.

Module Qb6O.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw Qhv.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yno s hp tab size stride segments owns ->Yno t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qat6 QnQ QyQ Qdf QatY QatE Qatj Qb6N Qatk.
Theorem Yeyq {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YOf s ->
Yo s ad ->sourceBase<=w2n ad<=w2n Yz ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->
Yno s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(YOf,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad/\exists end_fields hp fresh,Yo t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yz/\
Yno t hp accounts 20 24(Ypf segments ad end_fields) (fun _ p=>Y8Q records ad p) /\account_list_catalog t hp(Ypf segments ad end_fields)(Y8Q records ad)(YeBG zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yj t ad 16=Word l/\forall k b len,fresh k b len ->w2n l<=w2n b) /\Y6I s t segments.
Proof.
intros M B Enter H(Low&High)Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeA7 s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry&fin&tab1&At&Fill&Exit&Me&He& (Lo&Hi) &Al&Ad&Old&G&Ke&Mem&Dom&Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply YeAo;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(Yeyp start entry fin ad tab1 accounts rv segments records zones M B(Yn _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments(fun _ p=>records p)Mem Dom Endian In)EntryCatalog Bounds
ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(YeAE F entry caller(proj1 Me)Here),Ke in K;injection K as<-;exact(conj Fit Query))Fill)
as(Result&end_fields&hp&fresh&Ptr&Align&Size&Room&Next&Lists&NewRange& (l&Offset&FloorList) &Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(Yno(Yl t)hp accounts 20 24(Ypf segments ad end_fields)(fun _ p=>Y8Q records ad p));rewrite Exit;exact Next|split].
- eapply YeAo;[exact Lists|lia| |auto|].
+intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+intros b len x S C;change(memory(Yl t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. split.
+exists l;split;[change(Yj(Yl t)ad 16=Word l);rewrite Exit;exact Offset|exact FloorList].
+intros b len a OldSeg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qb6O.

Module Qb6P.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw Qat5 Qat7 QnQ Qat8 Qat9 Qit Qdf QatY QatE Qatk Qhv Qb6O Qatl.
Definition Yeyr {F}(s:state 64 F)ptr records zones(rs:word 64->Prop)(zs:YAi):=
(forall p,rs p ->records p \/p=ptr) /\forall b len,YKu rs zs b len ->
YKu records zones b len \/exists l,Yj s ptr 16=Word l/\w2n l<=w2n b.
Theorem Yeys {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Yno s hp accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',Yo t next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n next) /\
Yno t next accounts 20 24 more(fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr/\Yo4 hp segments records zones more records' zones' /\Yeyr t ptr records zones records' zones' /\Y6I s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeAa s hp accounts 20 24 segments(fun _ p=>records p)In)as(Layout&Values).
pose proof(YeAb s hp accounts 20 24 Ms Layout)as Base.
pose proof(YeAW s accounts hp Ms Layout)as Low.
destruct(YeAZ s t accounts key ptr records Ms Table Key Values Run)as[(Member&Fr)|(entry&fin&At&Tail&Pre&K&Exit)].
- exists hp,segments,records,zones;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Yno(Yl t)hp accounts 20 24 segments(fun _ p=>records p));rewrite Fr;exact In|split].
+eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+split;[exact Member|split;[apply Y2J|]]. split;[split;intros;left;assumption|]. intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Yno entry hp accounts 20 24 segments(fun _ p=>records p))by(change(Yno(Yl entry)hp accounts 20 24 segments(fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(Yeyq start entry fin hp accounts key(ValWord ptr)segments records zones M B(Yn _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result&end_fields&next&fresh&Ptr&Align&Size&Room&Next&Rows&NewRange& (l&Slot&ListBase) &Kept).
injection Result as Eq;subst ptr.
exists next,(Ypf segments hp end_fields),(Y8Q records hp),(YeBG zones hp fresh);split;[change(Yo(Yl t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+split;[change(Yno(Yl t)next accounts 20 24(Ypf segments hp end_fields)(fun _ p=>Y8Q records hp p));rewrite Exit;exact Next|split].
*eapply catalog_same_frame;[exact Exit|intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
*split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p[->|R];[right;lia|left;exact R]|apply YeBL;exact NewRange]]|]]. split.
-- split;[intros p[->|Old];tauto|].
intros b len(p&kind&A&Z);unfold YeBG in Z;destruct(decide(p=hp))as[->|N].
++right;exists l;split;[change(Yj(Yl t)hp 16=Word l);rewrite Exit;exact Slot|exact(ListBase kind b len Z)].
++left;exists p,kind;destruct A as[Eq|Old];[congruence|auto].
-- intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw Qat5 Qat7 QnQ Qat8 Qat9 Qit Qdf QatY QatE Qatk Qatl Qhv Qb6P.
Theorem Yeyt {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
YcM s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\rs ptr/\
(forall b len,segments b len ->more b len) /\Y6I s t segments/\Yo4 hp segments records zones more rs zs/\Yeyr t ptr records zones rs zs/\YcM t stop tab more rs zs.
Proof.
intros M Base Enter(H&Name&Floor&Bounds&Index&Lists)Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeAa s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&_).
pose proof(YeAW s tab hp Ms Layout)as Low.
destruct(Yeys start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia)Name Key Index Lists Bounds Query Fit Run)
as(stop&more&rs&zs&Ptr&Align&Grow&Ext&Sized&Next&Post&Member&Progress&Private&Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|split;[exact Private|]]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_ensure_account,s)(proj1 Ms)eq_refl _ _ Run);exact Name.
Qed.
End Qb6Q.

Module Qb6R.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qas QY Qb6Q Qb6P.
End Qb6R.

Module Qb6S.
Import Base Classical.
Import words.
Import panSem.
Import Qdf Qhv QnQ QyQ QdV Qaq QY.
Open Scope N_scope.

Definition Yeyu {F}(s:state 64 F)(records:word 64->Prop)(b:word 64)len:=
(records b/\len=40) \/exists ad kind,records ad/\Yj s ad(YvY kind)=Word b/\len=24.

Theorem Yeyv {F}(t:state 64 F)hp top tab parts records zones more rs zs(c:word 64)k:
Yo4 hp parts records zones more rs zs ->YcM t top tab more rs zs ->
w2n c+k<=w2n hp ->(forall ad,records ad ->YU ad 40 c k) ->
(forall b len,YKu records zones b len ->YU b len c k) ->
forall b len,Yeyu t rs b len ->YU b len c k.
Proof.
intros(_&GrowRecords&GrowZones) (_&_&_&_&_&Lists)Below Recs Zones b len[(R& ->)|(ad&kind&R&Slot& ->)].
- destruct(GrowRecords b R)as[Old|New];[exact(Recs b Old)|right;lia].
- destruct(YeBh t top more rs zs ad kind b Lists R Slot)as(base&n&Region&Start&End).
destruct(GrowZones base n(ex_intro _ ad(ex_intro _ kind(conj R Region))))as[Old|Fresh];[|right;lia].
destruct(Zones base n Old);[left|right];lia.
Qed.
End Qb6S.

Module QCX.
Import Base Classical.
Import words.
Import panSem.
Import QBv Qww QaH Qdj QfK Qfj Qaq Qio Qad Qae QU QcC Qgb QdM QY.
Open Scope N_scope.

Theorem YI4 {F}(s:state 64 F)hp tab P vals parts b n c k:
Y0s s hp tab P vals ->YSW s hp tab 20 24 parts b n ->
P c k ->YU b n c k.
Proof.
intros Ac(ks&ns&ord&pos&cap&Layout&Limit&Min&Count&_&Piece)Owned.
assert(Use:forall keys nodes order p capacity,YdE s tab keys nodes order p 20 24 capacity ->
Yj s tab 80=Word(n2w capacity) ->w2n order+(capacity+1)*8<=w2n hp ->
YvH P tab 24 keys nodes order capacity ->YU b n c k).
{ intros keys nodes order p capacity Other Read Bound Sep.
destruct Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Other as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite Keys in Keys';injection Keys' as<-;rewrite Nodes in Nodes';injection Nodes' as<-;rewrite Order in Order';injection Order' as<-.
rewrite Count in Read;injection Read as Eq;rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);lia);subst capacity.
destruct(Sep c k Owned)as(T&K&N' &O).
destruct Piece as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold YU in*;tauto. }
destruct Ac as[(keys&nodes&order&half&Ly&Head&_&_&_&_&_&End&Sep)|
((keys&nodes&order&half&p&next&Sep& ((Ly&Head) &_) &_&_&_&_&_&_&End) &_)].
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
Qed.

Import QrJ Qas QyQ QdV.
Theorem Yeyw {F}(s:state 64 F)hp tab registry R X parts records zones rec r:
Yjg s hp tab registry R X ->registry rec r ->
(forall b len,(records b/\len=40 \/exists ad kind,records ad/\Yj s ad(YvY kind)=Word b/\len=24) ->
(forall c k,YZ r c k ->YU b len c k) /\(forall c k,R c k ->YU b len c k)) ->
forall b len,Yeo s hp tab parts records zones b len ->
(forall c k,YZ r c k ->YU b len c k) /\(forall c k,R c k ->YU b len c k).
Proof.
intros(_&_&Accounts)Row Other b len[Table|Memory];[|exact(Other b len Memory)].
split;intros c k Owned;apply(YI4 s hp tab(YuZ registry R X)(YFM registry)parts b len c k Accounts Table).
- right;right;exists rec,r;exact(conj Row(or_introl Owned)).
- left;exact Owned.
Qed.
End QCX.

Module Qx5.
Import Base Classical.
Import words.
Import panSem.
Import Qdf Qhv QnQ QyQ QdV Qaq QY Qb6P Qb6S Qas Qpv QCX QrJ QPP Qcp QeP Qkk.

Open Scope N_scope.
Definition YkY(registry:word 64->table_instance->Prop) (R:word 64->N->Prop)records zones:=
forall c k,R c k \/(exists p r,registry p r/\YZ r c k) ->
(forall ad,records ad ->YU ad 40 c k) /\forall b len,YKu records zones b len ->YU b len c k.

Theorem Yeyx {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr r:
Yfd X origin s hp rows R out ->YcM s hp tab parts records zones ->
Yjg u h tab nextrows R X ->nextrows ptr r ->YcM u h tab more rs zs ->
(rows ptr r \/exists l,ptr=hp/\Yj u ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->
Yo4 hp parts records zones more rs zs ->Yeyr u ptr records zones rs zs ->
YkY rows R records zones ->forall b len,Yeo u h tab more rs zs b len ->
(forall c k,YZ r c k ->YU b len c k) /\(forall c k,R c k ->YU b len c k).
Proof.
intros Group Cat Accounts Row Current Origin Grow(Created&NewZones)Apart.
refine(Yeyw u h tab nextrows R X more rs zs ptr r Accounts Row _).
intros b len Private.
assert(Old:forall c k,w2n c+k<=w2n hp ->(R c k \/exists p q,rows p q/\YZ q c k) ->YU b len c k).
{ intros c k End Member;destruct(Apart c k Member)as(Rec&Zones).
exact(Yeyv u hp h tab parts records zones more rs zs c k Grow Current End Rec Zones b len Private). }
split.
- intros c k Seg;destruct Origin as[Existing|(l& -> &Offset&Extent)].
+apply Old;[|right;exists ptr,r;auto].
destruct(proj1(proj1(proj1 Group))ptr r Existing)as(_&_& (_&Ready&_) &_).
exact(proj2(proj2(YBL s hp r c k Ready Seg))).
+destruct(Extent c k Seg)as(Low&High);destruct Cat as(_&_&_&Bounds&_&Catalog).
destruct Catalog as[Lists Recs Coverage RecordApart ListApart Limit].
destruct Private as[(Member& ->)|(ad&kind&Member&Slot& ->)].
*destruct(Created b Member)as[Was| ->];[|left;exact Low].
destruct(Recs b Was)as(v&n&O&Start&End);specialize(Bounds v n O);left;lia.
*destruct(YeBh u h more rs zs ad kind b(proj2(proj2(proj2(proj2(proj2 Current)))))Member Slot)as(v&n&Zone&Start&End).
destruct(NewZones v n(ex_intro _ ad(ex_intro _ kind(conj Member Zone))))as[(q&j&Src&Z)|(l' &Observed&Floor)].
-- specialize(Limit q j v n Src Z);left;lia.
-- rewrite Offset in Observed;injection Observed as<-;right;lia.
- intros c k L;apply Old;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|left;exact L].
Qed.
End Qx5.

Module Qb6T.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qb6B Qb6C Qb6F Qje QyQ QdV QAy QaO Qpq Qas Qah Qb6G Qb6L Qb6R Qx5.
End Qb6T.

Module Qb6U.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QbG QGO QiC.

Import Qjz.
Theorem Yeyy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top(X:word 64->N->Prop)extra(post:word 64->(word 64->N->Prop)->(word 64->Prop)->YAi->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
Yjr s bs tx msg owns X ->
(forall parts records zones old fresh,extra hp parts records zones ->YcM s hp dir parts records zones ->
List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->
YcY s hp(Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yt2 parts records zones r) ->
exists more rs zs,Yo4 hp parts records zones more rs zs/\YcM t top dir more rs zs/\post top more rs zs) ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns post.
Proof.
intros owns M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &Evidence) &IX)H Stop Al Span Cover DirCover IxCover G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yh9 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&n' &O&Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold Yh9;tauto. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
destruct(DirCover parts records zones old fresh Evidence Dir B T Group Sep)as(more&rs&zs&Step&Dt&Post).
assert(Protect:forall b k,Ycw parts records zones b k ->Ycw more rs zs b k).
{ intros b k O;pose proof O as((q&m&Q&A&E) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q m Q).
apply(YW6 hp _ _ _ _ _ _ _ _ O ltac:(lia)Step). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YAC t top more rs zs msg).
{ split;[exact(Protect _ _(proj1 Heat))|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|intros b k S;apply Protect;exact(Yeb3 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I b k S)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,more,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkD;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I b k S;apply Protect;exact(Sep r I b k S).
- rewrite G by(cbn;tauto);exact Name.
- intros b k S;apply Protect;exact(Safe b k S).
- exact(YeBi hp dir _ _ _ _ _ _ floor Floor Bound Step).
- destruct Regions as(Bs&TxR&Ce&Bu&Ky);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- exact(conj(conj(Protect _ _ Packet)HeatT)Post).
Qed.
End Qb6U.

Module Qb6V.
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
Import Qaxd Qaxc Q0I QT2 QbQ QXo QaDh QVq QR6 QaO Qad Qae QU QJ Qaf QaQ QPP Qaa Qac QQ QN QT QZ QY.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yeyz {F}(s t:state 64 F)ad tab1 ret:
mapped s ->Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yz ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(Y43,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,YAq caller ad tab1 l1(Build_record_table 0 32 32 4) /\YeNW caller/\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached Y43 s YXg caller/\evaluate(YXg,caller)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yo caller stop/\w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n l1/\
w2n l1+24<=w2n d1/\w2n d1+160<=w2n l2/\w2n l2+24<=w2n d2/\w2n d2+64<=w2n l3/\w2n l3+24<=w2n d3/\w2n d3+48<=w2n stop<=w2n Yz/\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->Ye5I caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(YeNZ s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem&KA1).
destruct(YeNa u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)
as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2&KA2).
destruct(YeNd v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)
as(caller&fin&l2&l3&d1&d2&d3&stop&HA&KA3&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YAq v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(Ye5H u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YAq v ad tab l1(Build_record_table off 32 32 4) ->
YAq caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(Ye5H v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split.
{ apply(Ye5H v caller ad tab1 l1 l1 0[16;24;32]Mv Mc T1v);try lia;try solve[cbn;intuition lia];exact Keep3. }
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
End Qb6V.

Module QOS.
Import Base Classical.
Import words.
Import panSem.
Import QBv Qww QaH Qdj QfK Qfj Qaq Qio Qad Qae QU QcC Qgb QdM QY.
Open Scope N_scope.

Import QCX Qpq Qdf Qzz Qati.
Lemma YVx {F}(s:state 64 F)hp dir P vals ks ns ord half b n:
accounts_at s hp dir P vals ks ns ord half ->
YtE dir ks ns ord(2*half)24 b n ->YSW s hp dir 20 24 P b n.
Proof.
intros[(Ly&Head&_&Min&_&_&_&End&Sep)|
(pos&next&Sep& ((Ly&Head) &_) &_&_&Min&_&_&_&End&_)]Piece.
- exists ks,ns,ord,(n2w 0),(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
- exists ks,ns,ord,pos,(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half))ltac:(auto)))(conj Sep Piece)).
Qed.

Lemma Yez0 {F}(s:state 64 F)hp dir P vals ks ns ord half parts records zones b n ad k p len:
accounts_at s hp dir P vals ks ns ord half ->YtE dir ks ns ord(2*half)24 b n ->
YcM s hp dir parts records zones ->records ad ->zones ad k p len ->YU b n p len.
Proof.
intros AT Seg(_&_&_&_&Index&Lists)Rec Zone.
destruct(catalog_coverage _ _ _ _ _ Lists ad k p len Rec Zone)as(q&span&Protected&Start&End).
pose proof(YVx s hp dir P vals ks ns ord half b n AT Seg)as Piece.
pose proof(YI4 s hp dir parts(Ye5N s parts(fun _ x=>records x))P b n q span Index Piece Protected)as[Before|After];unfold YU;lia.
Qed.
End QOS.

Module Qb6W.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import QBv Qpq QOS QCX Qaq Qfj QaH QiH Qzz Qdf Qb2 QT Qad QU QY QQ Qae.
Open Scope N_scope.

Lemma Yez1 {F}(s:state 64 F)hp tab P Q v w:
sourceBase<=w2n tab ->Y0s s hp tab P v ->Y0s s hp tab Q w ->
Y0s s hp tab(fun b len=>P b len \/Q b len)v.
Proof.
intros Low A B;destruct(YJO _ _ _ _ _ A)as(ks&ns&ord&half&AT).
apply(Y2g _ _ _ _ _ ks ns ord half).
assert(Sep:YvH(fun b len=>P b len \/Q b len)tab 24 ks ns ord(2*half)).
{ apply Y8i;intros b n[Own|Own]c k Seg.
- exact(proj2(proj2(proj2(YeNn s hp tab P v ks ns ord half Low AT c k Seg)))b n Own).
- exact(YI4 s hp tab Q w P c k b n B(YVx s hp tab P v ks ns ord half c k AT Seg)Own). }
destruct AT as[(Ly&Hd&Em&Mn&Ak&An&Ao&End&_)|
(pos&next&_&Ready&Nx&Twice&Mn&Ak&An&Ao&End&Rows)].
- left;exact(conj Ly(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- right;exists pos,next;exact(conj Sep(conj Ready(conj Nx(conj Twice(conj Mn(conj Ak(conj An(conj Ao(conj End Rows))))))))).
Qed.

Definition Yez2 {F}(s:state 64 F)(hp tab key:word 64):=
exists(Q:word 64->N->Prop)vals,Y0s s hp tab Q vals/\
(forall b len,Q b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
forall a,Ycy key 20 a ->exists b len,Q b len/\YB b len a.

Lemma Yez3 {F}(s t:state 64 F)hp top tab key:
Yez2 s hp tab key ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yez2 t top tab key.
Proof.
intros(Q&vals&A&Fits&Cover)Grow Dom Byte Keep.
exists Q,vals;split;[exact(YeNU s t hp top tab Q Q vals vals A Grow Dom Byte(fun b len O=>or_introl O)(fun v O=>O)Keep)|].
split;[intros b len O;specialize(Fits b len O);lia|exact Cover].
Qed.

Lemma Yez4 {F}(s:state 64 F)hp tab parts records zones key:
YcM s hp tab parts records zones ->
(forall a,Ycy key 20 a ->exists b len,parts b len/\YB b len a) ->Yez2 s hp tab key.
Proof.
intros(_&_&_&Fits&Index&Lists)Cover.
exists parts,(Ye5N s parts(fun _ ad=>records ad));exact(conj Index(conj Fits Cover)).
Qed.

Theorem Yez5 {F}(s t:state 64 F)heap acc owns vals key ad ret:
Y0s s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->
Yez2 s heap acc key ->w2n key+20<=dimword 64 ->
Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->sourceBase<=w2n acc ->
mapped s ->Ya s(strlit "t")acc ->Ya s(strlit "key")key ->Ya s(strlit "value")ad ->vals ad ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yz/\Y0s t stop acc owns vals/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros State Bounds(Q&vs&Other&QB&Qry)Fit Hp Al Limit Base M T K V Own Run.
destruct(YeNV s t heap acc(fun b len=>owns b len \/Q b len)vals key ad ret
(Yez1 s heap acc owns Q vals vs Base State Other)
ltac:(intros b len[I|I];[apply Bounds|apply QB];exact I)
ltac:(intros a W;destruct(Qry a W)as(b&n&I&C);exists b,n;exact(conj(or_intror I)C))
Fit Hp Al Limit Base M T K V Own Run)as(top&H&A&Span&Both&Keep).
exists top;refine(conj H(conj A(conj Span(conj _(fun b n a I=>Keep b n a(or_introl I)))))).
exact(YeNU t t top top acc _ owns vals vals Both(N.le_refl _)eq_refl eq_refl(fun b n I=>or_introl(or_introl I))(fun v I=>I)(fun a _=>eq_refl)).
Qed.
End Qb6W.

Module Qb6X.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb6V QrJ Qb6W.
Theorem Yez6 {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->Yjg s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
Yez2 s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(YOf,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows', (exists r l,ptr=heap/\ rows' ptr r/\(forall p q,rows' p q ->rows p q \/(p=ptr/\q=r)) /\Yj t ptr 16=Word l/\
forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YFM rows' ptr/\
Yfd X s0 t heap' rows' R out/\Yjg t heap' acc rows' R X.
Proof.
intros Inv(Acc&Base&AS)M K Q Fit Run.
pose proof Inv as(G&Reg);pose proof Reg as(Below&Data&Disj&Formed&Ro&Hp&Al&Limit).
pose proof(YeNi s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1&_&O3).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&CallA&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_=>destruct(YdT en z(n2w 40)val(proj1 M)eq_refl CallA)as(p&Ptr&Grow&Lim2& -> &Mem&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yo in Hp';rewrite Hp' in Ptr;injection Ptr as<-.
set(tab1:=Yab heap(n2w 40))in*.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YQ _ _ _ _ CallA M).
assert(He:Yo entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite Yor by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ&_&BeZ&_).
destruct(Yeyz entry u heap tab1 _ Me He ltac:(unfold sourceBase in*;lia)Lim2 ltac:(apply aligned_align)(YaS _ _ _)Grow Tail)
as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&Extent&HA&KA&At&Pub&FrU&Mc&AdC&Hc&Bd1&Bd2&Bd3&Bd4&Bd5&Bd6&Bd7& (Bd8&Bd9) &Before&Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries&Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yak _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YeNC X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1&_&Lfirst&_).
destruct T1 as((Dom0&Cell0) &T88&Empty1).
destruct(YeN9 caller l1 tab1 R YzV ltac:(unfold sourceBase in*;lia) (proj2(proj2 Extent))
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks&ns&ord&half&St&Segs).
assert(Upper:forall c k,YZ(fresh_row tab1 ks ns ord half)c k ->w2n c+k<=w2n l1).
{ intros c k S;exact(proj2(proj2(YBL caller l1 _ c k(proj1(proj2 St))S))). }
assert(StHigh:YeJc caller stop(fresh_row tab1 ks ns ord half)R).
{ destruct St as(Width&Ready&Apart&Own);exact(conj Width(conj(YqI caller l1 stop _ Ready ltac:(lia))(conj Apart Own))). }
set(rn:=fresh_row tab1 ks ns ord half)in*.
assert(Cell:memory caller heap=Word(Yx rn)).
{ unfold Yj in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(YeNf X s0 caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)
Cell DomH StHigh ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap/\q=rn))in*.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y6g caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YB in Ca;lia. }
assert(InvC:Yfd X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:Y0s caller stop acc(YuZ rows' R X)(YFM rows')).
{ apply(YeNU s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r&H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec&r& [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold YXg in Pub.
destruct(YaD(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YeK1 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
destruct(Yez5 en2 z2 stop acc(YuZ rows' R X)(YFM rows')key heap v2 ASc(YeNh X s0 caller stop rows' R out InvC)
(Yez3 s caller heap stop acc key Q ltac:(lia)DomC BeC MemKeep)Fit Hc AlC Bd9 ltac:(lia)Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2&Ht2&At2&Bound2&AS2&Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2&_&Be2&_).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as<-.
pose proof(Yap(strlit "bal_accounts")Yhh Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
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
- apply(Yqt X s0 z2);[transitivity(Yl u);[reflexivity|exact Fin]|].
split;[exact(YeNg X s0 caller z2 stop stop2 rows' R G2 ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:Yjg z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with|-Yjg ?T _ _ _ _ _=>change(Yjg(Yl T)stop2 acc rows' R X);
replace(Yl T)with(Yl z2)by(rewrite<-Fin;reflexivity)end.
exact AI.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb6V QrJ Qb6X Qb6W.
Theorem Yez7 {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->Yjg s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
Yez2 s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ q c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r/\ (rows ptr r \/ (exists l,ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l))) /\
Yfd X s0 t heap' rows' R out/\Yjg t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc&Base&AS).
rewrite ensure_body_exact in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YeNl s heap acc rows R X AS)as Outer.
pose proof(Yyj en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfd X s0 s1 heap rows R out)by exact(Yqt X s0 s s1 heap rows R out F1 Inv).
assert(A1:Yjg s1 heap acc rows R X)by(change(Yjg(Yl s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YxK).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite Yor by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YLz en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(YeNk _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YND en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YeK6 _ _ _ _ Gd)as Fu.
exists heap,rows;split;[intros;left;assumption|];split;[lia|split;[intros rec r H;exact H|split;[destruct Own as(r&H);exists r;exact(conj H(or_introl H))|split]]].
+apply(Yqt X s0 s1);[exact Fu|exact I1].
+lazymatch goal with|-Yjg ?T _ _ _ _ _=>change(Yjg(Yl T)heap acc rows R X);
replace(Yl T)with(Yl s1)by(rewrite<-Fu;reflexivity)end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YLz en z1 val Get)as[Missing|(st&v&_&_&Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeK5 _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
assert(Q1:Yez2 s1 heap acc key)by(change(Yez2(Yl s1)heap acc key);rewrite F1;exact Q).
destruct(Yez6 X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q1 Fit Tail)as(heap' &rows' & (r&l&Eq&Row&Class&Field&Bounds) &Le&Incl&Own&I2&A2).
exists heap',rows';split;[intros p q Member;destruct(Class p q Member)as[Old|(-> & ->)];[now left|right;exists l;auto]|];split;[exact Le|split;[exact Incl|split;[exists r;split;[exact Row|right;exists l;exact(conj Eq(conj Field Bounds))]|split]]].
+apply(Yqt X s0 u);[reflexivity|exact I2].
+lazymatch goal with|-Yjg ?T _ _ _ _ _=>change(Yjg(Yl T)heap' acc rows' R X);
replace(Yl T)with(Yl u)by reflexivity end.
exact A2.
Qed.

Theorem Yez8 {F} X(s0 s t:state 64 F)heap rows R out acc key ptr:
Yfd X s0 s heap rows R out ->Yjg s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key ->
(forall a,Ycy key 20 a ->exists b n,X b n/\YB b n a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr/\ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ q c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r/\ (rows ptr r \/ (exists l,ptr=heap/\Yj t ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l))) /\
Yfd X s0 t heap' rows' R out/\Yjg t heap' acc rows' R X.
Proof.
intros Group Accounts M Key Query Fit Run.
refine(Yez7 X s0 s t heap rows R out acc key ptr Group Accounts M Key _ Fit Run).
exists(YuZ rows R X),(YFM rows);split;[exact(proj2(proj2 Accounts))|split].
- exact(YeNh X s0 s heap rows R out Group).
- intros a W;destruct(Query a W)as(b&n&I&C);exists b,n;exact(conj(or_intror(or_introl I))C).
Qed.
End Qb6Y.

Module Qb6Z.
Import Base Classical.
Import words.
Import panSem.
Import Qdf Qhv QnQ QyQ Qaq QY Qb6P Qx5 Qas Qpv QrJ QPP Qcp.
Open Scope N_scope.

Theorem Yez9 {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr:
Yfd X origin s hp rows R out ->YcM s hp tab parts records zones ->
YcM u h tab more rs zs ->Yo4 hp parts records zones more rs zs ->
Yeyr u ptr records zones rs zs ->
(forall p r,nextrows p r ->rows p r \/exists l,p=ptr/\ptr=hp/\Yj u ptr 16=Word l/\
forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) ->
YkY rows R records zones ->YkY nextrows R rs zs.
Proof.
intros Group Cat Dir(_&GrowRecords&GrowZones) (Created&NewZones)Registry Apart c k Source.
destruct Cat as(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit]).
assert(Carry:w2n c+k<=w2n hp ->(R c k \/exists p r,rows p r/\YZ r c k) ->
(forall ad,rs ad ->YU ad 40 c k) /\forall b len,YKu rs zs b len ->YU b len c k).
{ intros End Member;destruct(Apart c k Member)as(OldRec&OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p&r&Member&Seg)].
- apply Carry;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|auto].
- destruct(Registry p r Member)as[Was|(l& -> & -> &Field&Ext)].
+apply Carry;[|right;exists p,r;auto].
destruct(proj1(proj1(proj1 Group))p r Was)as(_&_& (_&Ready&_) &_).
exact(proj2(proj2(YBL s hp r c k Ready Seg))).
+destruct(Ext c k Seg)as(Low&High);split.
*intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b&n&O&Start&End);specialize(Bounds b n O);left;lia.
*intros b len Known;destruct(NewZones b len Known)as[(p&j&Old&Z)|(l' &Seen&Start)].
-- specialize(Limit p j b len Old Z);left;lia.
-- rewrite Field in Seen;injection Seen as<-;right;lia.
Qed.

Theorem YezA {F}(s:state 64 F)hp tab parts records zones rows rows' R R':
YcM s hp tab parts records zones ->YkY rows R records zones ->
(forall c k,R' c k ->R c k \/w2n hp<=w2n c) ->
(forall p r,rows' p r ->forall c k,YZ r c k ->
(exists old,rows p old/\YZ old c k) \/w2n hp<=w2n c) ->
YkY rows' R' records zones.
Proof.
intros(_&_&_&Bounds&_& [Lists Recs Covers RA LA Limit])Apart Regions Registry c k Source.
assert(New:w2n hp<=w2n c ->(forall ad,records ad ->YU ad 40 c k) /\
forall b len,YKu records zones b len ->YU b len c k).
{ intros Start;split.
- intros ad Old;destruct(Recs ad Old)as(b&n&O&B&E);specialize(Bounds b n O);left;lia.
- intros b len(p&j&Member&Z);specialize(Limit p j b len Member Z);left;lia. }
destruct Source as[L|(p&r&Member&Seg)].
- destruct(Regions c k L)as[Old|Above];[apply Apart;auto|exact(New Above)].
- destruct(Registry p r Member c k Seg)as[(old&O&Sg)|Above];[apply Apart;right;exists p,old;auto|exact(New Above)].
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
Import alignment.
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qas QY Qb6Q Qb6P Qb6Y Qb6Z Qx5.
Theorem YezB {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yw1 s ->
Yfd X s0 s hp rows R out ->Yjg s hp acc rows R X ->YcM s hp acc segments records zones ->
Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b n,X b n/\YB b n a) ->
(forall a,Ycy key 20 a ->exists b n,segments b n/\YB b n a) ->
YkY rows R records zones ->evaluate(Yw1,s)=(Some(panSem.Return ret),t) ->
exists u last ptr top nextrows more rs zs r,
reached Yw1 s after_ensure u/\evaluate(after_ensure,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
Ya u(strlit "ad")ptr/\nextrows ptr r/\rs ptr/\ (rows ptr r \/exists l,ptr=hp/\Yj u ptr 16=Word l/\forall c k,YZ r c k ->w2n ptr+40<=w2n c/\w2n c+k<=w2n l) /\Yeyr u ptr records zones rs zs/\YkY nextrows R rs zs/\
Yfd X s0 u top nextrows R out/\ Yjg u top acc nextrows R X/\
Yo4 hp segments records zones more rs zs/\YcM u top acc more rs zs/\
Y6I s u segments/\
w2n hp<=w2n top/\(forall k,k<>strlit "ad" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Base Root Inv AI Cat K Fit QX QC Apart Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(reached_root Yw1 s)as At;rewrite write_body_shape in At,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)
as(vs&b&ls&rt&val&mid&last&Args&Look&Visit&Call1&Post&Tail&Exit&Cl).
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[ProofBatch0071.Q0I.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[ptr]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ien:Yfd X s0 en hp rows R out)by exact(Yqt X s0 s en hp rows R out eq_refl Inv).
assert(Aen:Yjg en hp acc rows R X)by(change(Yjg(Yl en)hp acc rows R X);exact AI).
assert(Cen:YcM en hp acc segments records zones)by exact(Yt1 s en hp acc segments records zones eq_refl Cat).
destruct(Yez8 X s0 en mid hp rows R out acc key ptr Ien Aen Ms eq_refl QX Fit Call1)as(top&nextrows&Class&Le&Inc& (r&Fresh&Origin) &Ig&Ag).
pose proof(proj2 Inv)as(_&_&_&_&_&H&Al&Limit).
change(reached Yw1 s(Yh guestFn_bal_ensure_account)en)in Visit.
destruct(Yeyt initial en mid hp acc segments records zones key ptr M Base(Yn _ _ _ _ _ _ Root Visit)Cen Al Limit eq_refl QC Fit Call1)
as(stop&more&rs&zs&AS&Span&Rec&Ext&Agree&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_&_&_&_&_&Ph&_);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end;exists u,last,ptr,stop,nextrows,more,rs,zs,r.
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YxK|split;[exact Fresh|split;[exact Rec|split;[exact Origin|split;[exact Private|split;[exact(Yez9 X s0 s mid hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart)|]]]]]]]]].
split;[exact(Yqt X s0 mid u stop nextrows R out eq_refl Ig)|split;[change(Yjg(Yl u)stop acc nextrows R X);exact Ag|split;[exact Growth|split;[exact(Yt1 mid u stop acc more rs zs eq_refl Final)|split;[exact Agree|split;[exact Le|intros name Other;unfold u;rewrite Yor by exact Other;reflexivity]]]]]].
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb6V QrJ Qaxa Ql2.
Theorem YezC {F} X(s0 s t:state 64 F)heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
Yfd X s0 s heap rows R out ->rows rec0 r0 ->
YoP(Yx r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(YcZ a0)(Qas.table_stride r0)key 32 ->
mapped s ->Ya s(strlit "t")(Yx r0) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,(forall c k,YZ r1 c k ->YZ r0 c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\Yx r1=Yx r0/\Yfd X s0 t stop(Y3G rows rec0 r1)R out.
Proof.
intros a0(G&Reg)H0 Rel M T K V Rv Run.
pose proof G as((Rows&_) &_);destruct(Rows rec0 r0 H0)as(_&_& (B32&Row&Apart&Owned) &_).
pose proof Reg as(Below&_&_&_&_&Hp&Al&Limit).
rewrite<-B32 in Rel,Owned.
destruct(YeKZ s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' &Out).
pose proof(Ykj s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->YB b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1&B2&B3).
exact(Frame b len x B1 B2 B3(proj1(Yfg R r0)Apart b len Rb)Cx). }
destruct(YGk(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&H&Grows&Fits).
destruct(YYn s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h&P&Ah).
rewrite H in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Reg':Y6g t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia)Keep).
destruct Rows' as[Same|(nodes&order&stop' &H' &_&Grown)].
- exists stop,r0;split;[intros;left;assumption|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeND X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(YqI t heap stop r0 Same Grows)|split;[exact Apart|rewrite<-B32;exact Out]]].
- unfold Yo in H';rewrite H in H';injection H' as<-.
set(r1:=QpK.relocated_row r0 heap nodes order).
pose proof Grown as((_&_&_& (_&_&_&_&_&pos' &nx&lv&sl&Lay' &_)) &_).
unfold r1,QpK.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order Yx]in Lay'.
pose proof Lay' as((_&NR&_) &_&KN&_).
assert(Segs:forall c k,YZ r1 c k ->YZ r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold YZ,YJQ,YtE,r1,QpK.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order Yx]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(YeND X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite<-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_&_&B3);left;lia.
Qed.
End Qb6b.

Module Qb6c.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf QPP Qib Qdo QaS QpK Qte.



Import Q7Q Qpv Qaxa Ql2 Qb6H Qoh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb6b.
Theorem YezD {F} X(s0 s u:state 64 F)rows rec0 r heap R out key:
let tab:=Yx r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
YoP tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(Qas.table_stride r)key 32 ->
evaluate(YeJx,s)=(None,u) ->
exists stop R1 r1,(forall c k,R1 c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YZ r1 c k ->YZ r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\(forall b len,R b len ->R1 b len) /\Yx r1=tab/\Yfd X s0 u stop(Y3G rows rec0 r1)R1 out/\
R1 heap 24/\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold YeJx in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(Yq6 _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yfd X s0 en1 heap rows R out)by(apply(Yqt X s0 s);[reflexivity|exact Inv]).
destruct(Yeyk X s0 en1 u4 rows heap R out val Ie Me(YeNG X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)
as(data&hp&DataAbove& -> &Grow&Inv1&Rh&Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in*.
assert(Iw:Yfd X s0 w hp rows(Y9S R heap data)out)by(apply(Yqt X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yor by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yor by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YxK).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yor by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&_&_&_&_&C4&_).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeK1 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yfd X s0 en2 hp rows(Y9S R heap data)out)by(apply(Yqt X s0 w);[reflexivity|exact Iw]).
destruct(YezC X s0 en2 z hp rows(Y9S R heap data)out rec0 r key heap v Ie2 H0(YeN8 _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Regions&Grow2&Addr&Inv2).
exists stop,(Y9S R heap data),r1;split;[intros b k[Old|[[->_]|[->_]]];auto;right;lia|split;[intros c k Seg;destruct(Regions c k Seg);[left;assumption|right;lia]|]]. split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(Yqt X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb6V QrJ Qaxg QdL.
Theorem YezE {F} X(s0 s u:state 64 F)rows heap R out l idx nv ret:
Yfd X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(YeK0,s)=(Some(panSem.Return ret),u) ->
exists stop R',(forall b k,R' b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Yfd X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z2&u6&Args&Look&Body&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact M.
assert(Ie:Yfd X s0 en heap rows R out)by(apply(Yqt X s0 s);[reflexivity|exact Inv]).
destruct(YeNN X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop&base&slots&ptr& -> &Grow&Inv2&Rb&Start&End&Slots&Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in*.
assert(I6:Yfd X s0 s6 stop rows(YeJS R heap base slots)out)by(apply(Yqt X s0 z2);[reflexivity|exact Inv2]).
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply YxK).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite Yor by discriminate;exact V).
clearbody s6.
destruct(YaD(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7&Store&Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybd s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_&Below6&_).
destruct(Below6 base(slots*40)Rb)as(_&_&B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(YLh _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite Yq by lia;lia)Width Store)as(GlobS&Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom&_&Endian&_).
pose proof(proj2(Ybj _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite Yq by lia;reflexivity).
pose proof(YeNx X s0 s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia)ltac:(lia)ltac:(lia)Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(YeJS R heap base slots);split;[intros b k[P|[-> [_ Above]]];auto|]. split;[exact Grow|split;[exact Incl|]].
apply(Yqt X s0 u7);[reflexivity|exact I7].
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf QPP Qib Qdo QaS QpK Qte.



Import Q7Q Qpv Qaxa Ql2 Qb6H Qoh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb6c Qb6d Qaxg.
Theorem YezF {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret:
let tab:=Yx r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
YoP tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(Qas.table_stride r)key 32 ->
evaluate(YT3,s)=(Some(panSem.Return ret),z) ->
exists stop R' r',(forall c k,R' c k ->R c k \/w2n heap<=w2n c) /\(forall c k,YZ r' c k ->YZ r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop/\(forall b len,R b len ->R' b len) /\Yx r'=tab/\Yfd X s0 z stop(Y3G rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfd X s0 en heap rows R out)by(apply(Yqt X s0 s);[reflexivity|exact Inv]).
pose proof(Yyj en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YxK).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yor by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(Yqt X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yor by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YxK).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite Yor by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaD YeJz YeK0 _ _ _ eq_refl Run2)as(u3&Choice&Up).
unfold YeJz in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.Q0I.loc]in Choice.
destruct(YLz en z1 val Get)as[Missing|(st&v&_&_&Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3&_&_&_&_&_&C3&_).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(YezD X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)
as(stop1&R1&r1&ListOrigin&RowOrigin&Grow1&Incl1&Addr1&I3&Rh&Lu3&Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(YezE X s0 u3 u2(Y3G rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop&R' &FinalOrigin&Grow&Incl&I4).
exists stop,R',r1;split;[intros c k S;destruct(FinalOrigin c k S)as[P|P];[exact(ListOrigin c k P)|right;lia]|split;[exact RowOrigin|]]. split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(Yqt X s0 u2);[reflexivity|exact I4].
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
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Ysv en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YeJe en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YND en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Yfd X s0 s3 heap rows R out)by(apply(Yqt X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YxK).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yor,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yor,Os2 by discriminate;exact V).
clearbody s3.
destruct(YezE X s0 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop&R' &FinalOrigin&Grow&Incl&I4).
exists stop,R',r;split;[exact FinalOrigin|split;[intros;auto|]]. split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(Yqt X s0 u2);[reflexivity|exact(YeNH X s0 _ _ _ _ _ rec0 r I4 H0)].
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb6V QrJ Qpq Qaxh Qb6e Qaxg.
Theorem YezG {F} X(s0 s3 last:state 64 F)heap1 rows1 R out acc w r slot idx nv ret:
Yfd X s0 s3 heap1 rows1 R out ->Yjg s3 heap1 acc rows1 R X ->rows1 w r ->mapped s3 ->
Ya s3(strlit "t")(Yx r) ->Ya s3(strlit "slot")slot ->Ya s3(strlit "idx")idx ->
FLOOKUP(locals s3)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Ycy slot 32 a ->exists b n,X b n/\YB b n a) ->
evaluate(YT3,s3)=(Some(panSem.Return ret),last) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n heap1<=w2n c) /\
(forall c k,YZ r' c k ->YZ r c k \/w2n heap1<=w2n c) /\
w2n heap1<=w2n top/\(forall b len,R b len ->R' b len) /\Yx r'=Yx r/\
Yfd X s0 last top(Y3G rows1 w r')R' out/\ Yjg last top acc(Y3G rows1 w r')R' X.
Proof.
intros I3 A3 Hr M3 T3 K3 Id3 V3 Shp QS Rest.
destruct A3 as(Acc3&Base3&AS3);destruct(YJO _ _ _ _ _ AS3)as(ks&ns&ord&half&AT).
set(Y:=YtE acc ks ns ord(2*half)24).
assert(W:YeNo heap1 rows1 R Y).
{ intros c k Seg;destruct(YeNn s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1&C2&C3&Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(YeNp X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(YeO0 _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(YezF _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)
as(stop&R' &r' &Lists&Segs&Le&InclR&Addr&I4).
pose proof I3 as((_&_&Fz3) &_).
pose proof I4 as((_&XS4&Fz4) &_).
pose proof(YeNq X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4&_&Be4&_).
set(rows2:=Y3G rows1 w r')in*.
assert(AT4:accounts_at last stop acc(YuZ rows2 R' X)(YFM rows2)ks ns ord half).
{ apply(Y8N s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply Y8i;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_&_&_&ApR&ApRows).
destruct O as[Rb|[Xb|(rec&q&H& [S'|(-> & ->)])]].
+exact(ApR b0 n0 Rb).
+destruct(YeNn s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_&_&_&Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+exact(proj1(ApRows rec q H)b0 n0 S').
+exact(proj2(ApRows rec q H)).
- intros v(q&Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yap(strlit "bal_accounts")Yhh Entries(YT3,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,R',r';split;[exact Lists|split;[exact Segs|split;[exact Le|split;[exact InclR|split;[exact Addr|split;[exact I5|]]]]]].
split;[rewrite GA;exact Acc3|split;[exact Base3|exact(Y2g _ _ _ _ _ _ _ _ _ AT4)]].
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
Import alignment.
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qaxh QaZ Qaxg Qpq QPP Qas Qb6K Qb6e Qb6f.
Theorem YezH {F} X(s0 s t:state 64 F)hp rows R out acc ad r slot idx nv ret:
mapped s ->Yjg s hp acc rows R X ->Yfd X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->
Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Ycy slot 32 a ->exists b n,X b n/\YB b n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n hp<=w2n c) /\
(forall c k,YZ r' c k ->YZ r c k \/w2n hp<=w2n c) /\
w2n hp<=w2n top/\(forall b len,R b len ->R' b len) /\Yx r'=Yx r/\
Yfd X s0 t top(Y3G rows ad r')R' out/\Yjg t top acc(Y3G rows ad r')R' X.
Proof.
intros M AI Inv Hr Ad Slot Index Value Shape Query Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv&last&Read&Rest& ->).
pose proof Inv as(((Rows&_) &_&Frozen) &_);destruct(Rows ad r Hr)as(Field&InDom&_).
cbn[ProofBatch0071.Q0I.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as<-.
set(u:=set_var(strlit "t")(Val(Word(Yx r)))s)in*.
assert(Iu:Yfd X s0 u hp rows R out)by exact(Yqt X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yx r))by(unfold u,Ya;apply YxK).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Yor by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Yor by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Yor by discriminate;exact Value).
assert(Au:Yjg u hp acc rows R X)by(change(Yjg(Yl u)hp acc rows R X);exact AI).
destruct(YezG X s0 u last hp rows R out acc ad r slot idx nv ret Iu Au Hr M T K I V Shape Query Rest)
as(top&R' &r' &Lists&Segs&Grow&Incl&Addr&Post&Acc).
exists top,R',r';split;[exact Lists|split;[exact Segs|split;[exact Grow|split;[exact Incl|split;[exact Addr|]]]]].
split;[apply(Yqt X s0 last);[reflexivity|exact Post]|change(Yjg(Yl last)top acc(Y3G rows ad r')R' X);exact Acc].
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
Import alignment.
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qb6B Qb6C Qb6F Qje QyQ QdV QAy QaO Qpq Qas Qah Qb6G Qb6L Qb6R Qx5 Qb6a Qb6g Qb6Z QPP.
Theorem YezI {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yw1 s ->
Yfd X s0 s hp rows R out ->Yjg s hp acc rows R X ->YcM s hp acc parts records zones ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
w2n key+20<=dimword 64 ->(forall a,Ycy key 20 a ->exists b n,X b n/\YB b n a) ->
(forall a,Ycy key 20 a ->exists b n,parts b n/\YB b n a) ->
(forall a,Ycy slot 32 a ->exists b n,X b n/\YB b n a) ->
YkY rows R records zones ->
evaluate(Yw1,s)=(Some(panSem.Return ret),t) ->
exists top more rs zs nextregions nextrows,w2n hp<=w2n top/\Yo4 hp parts records zones more rs zs/\YcM t top acc more rs zs/\YkY nextrows nextregions rs zs/\Yfd X s0 t top nextrows nextregions out/\Yjg t top acc nextrows nextregions X.
Proof.
intros M Base Root Inv AI Cat Ad Sl Id V Shape Fit Addr Qc Qs Sites Run.
destruct(YezB X initial s0 s t hp rows R out acc key ret parts records zones M Base Root Inv AI Cat Ad Fit Addr Qc Sites Run)
as(u&last&ptr&h&nextrows&more&rs&zs&r&Site&Tail&Exit&Ptr&Row&Member&Origin&Created&Private&Iu&Au&Growth&Dir&Agree&PrefixGrow&Loc).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Mu.
pose proof(Yeyx X s0 s u hp h rows nextrows R out acc parts records zones more rs zs ptr r Inv Cat Au Row Dir Origin Growth Created Sites)as Disjoint.
assert(K:Ya u(strlit "slot")slot)by(unfold Ya;rewrite Loc by discriminate;exact Sl).
assert(I:Ya u(strlit "idx")idx)by(unfold Ya;rewrite Loc by discriminate;exact Id).
assert(Val:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(rewrite Loc by discriminate;exact V).
destruct(YezH X s0 u last h nextrows R out acc ptr r slot idx nv ret Mu Au Iu Row Ptr K I Val Shape Qs Tail)
as(top&R' &r' &ListOrigin&RowOrigin&Grow&Inc&Same&Final&Accounts).
pose proof(proj2 Final)as(_&_&_&_&_&Post&_).
pose proof(proj2 Iu)as(_&_&_&_&_&H&Al&Limit).
assert(Keep:forall b len,Yeo u h acc more rs zs b len ->
forall a,YB b len a ->memory last a=memory u a).
{ intros b len Piece a Cell;destruct(Ync u h acc more rs zs Dir b len Piece)as(Low&Width&Bound).
destruct(Disjoint b len Piece)as(Diff&Lists).
refine(Yeyo X s0 u last h nextrows R out ptr r slot idx nv ret b len a Mu Iu Row Ptr K I Val Shape Qs Low Width Bound Cell Diff _ Tail).
intros c k Only;pose proof(Lists c k Only);unfold YB,YU in*;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Be&_).
assert(Name:FLOOKUP(globals last)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts")).
{ exact(Yap _ _(proj1 accounts_key_preserved)(after_ensure,u)(proj1 Mu)eq_refl _ _ Tail). }
assert(Done:YcM last top acc more rs zs).
{ apply(Ypj u last h top acc more more rs zs Dir Mu D Be Post Grow(or_introl eq_refl)Name).
intros b n P a W;exact(Keep b n P a W). }
set(postrows:=Y3G nextrows ptr r').
assert(Separated:YkY postrows R' rs zs).
{ refine(YezA u h acc more rs zs nextrows postrows R R' Dir Private ListOrigin _).
intros p q[(Ne&Old)|(-> & ->)]c k Seg.
- left;exists q;auto.
- destruct(RowOrigin c k Seg)as[Was|Above];[left;exists r;auto|right;assumption]. }
exists top,more,rs,zs,R',postrows;split;[lia|split;[exact Growth|split;[exact(Yt1 last t top acc more rs zs Exit Done)|split;[exact Separated|split]]]].
- apply(Yqt X s0 last);[exact Exit|exact Final].
- change(Yjg(Yl t)top acc postrows R' X);rewrite Exit;exact Accounts.
Qed.
End Qb6h.

Module QBf.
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

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import QaO Q5H QjD Qb6A QCS Qb6B Qb6G Qb6F Q0I Qpv Qaxj Qaxh Qpq QrJ Qaxg QPP QW2 QdA Qb2 QiC Qb67 QG Qhv QeH Qem.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Local Definition add_names:=Eval vm_compute in grow_preparation 18[strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qah.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member Yw1)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb6M QdV Qb6B Qhv QrJ Qb6T Qx5 Qjz Qb6U Qb6h.
Definition YCc {F} X(s:state 64 F)dir out hp(parts:word 64->N->Prop)records zones:=
exists origin registry regions,Yfd X origin s hp registry regions out/\ Yjg s hp dir registry regions X/\YkY registry regions records zones.
End QBf.

Module Q2w.
Import Base Classical.
Import words.
Import panSem.
Import Qzz Qmn Qnq QcC QaH Qdj QdM QY Qcp.
Open Scope N_scope.

Lemma YezJ {F}(s:state 64 F)hp dir parts(records:word 64->Prop):
Yno s hp dir 20 24 parts(fun _ p=>records p) ->
Yhc s dir(n2w 20*n2w 8)%w records.
Proof.
intros[(ks&ns&ord&half&Layout&Head&_) |(_&Vals)].
- destruct Layout as(_&_&_&_&_&_&_&_&Nodes&_).
exists ns,(n2w 1);split;[exact Nodes|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v Small;change(0<w2n i<1)in Small;lia.
- destruct Vals as(ns&nx&Nodes&Next&Values);exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v I Tag Value;exact(Values i v I Tag Value s(fun _ _ _ _ _=>eq_refl)).
Qed.

Theorem YezK {F}(s:state 64 F)hp dir parts other(records extra:word 64->Prop):
Yno s hp dir 20 24 parts(fun _ p=>records p) ->Yno s hp dir 20 24 other(fun _ p=>extra p) ->
Yno s hp dir 20 24 parts(fun _ p=>records p/\extra p).
Proof.
intros[Empty|(Live&ns&nx&Ns&Nx&Vals)]More;[now left|right;split;[exact Live|]].
destruct(YezJ s hp dir other extra More)as(nodes&next&D&E&Added).
destruct D as(_&D),E as(_&E);rewrite(proj2 Ns)in D;injection D as<-;rewrite(proj2 Nx)in E;injection E as<-.
exists ns,nx;split;[exact Ns|split;[exact Nx|]].
intros i v I Tag Value u Kept;exact(conj(Vals i v I Tag Value u Kept)(Added i v I Tag Value)).
Qed.
End Q2w.

Module QEv.
Import Base Classical.
Import words.
Import panSem.
Import QnQ QyQ Qf0 QY Qae Qdf Qaq Q2w.
Open Scope N_scope.

Definition YGu(az bz:YAi):YAi:=
fun ad kind b len=>YwH(az ad kind)b len/\YwH(bz ad kind)b len.
Lemma YezL {F}(s:state 64 F)az bz ad kind:
let off:=YvY kind in let width:=Yw0 kind in
YKe s(az ad kind)ad off width ->YKe s(bz ad kind)ad off width ->
YKe s(YGu az bz ad kind)ad off width.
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

Theorem YezM {F}(s:state 64 F)hp parts other records extra az bz:
account_list_catalog s hp parts records az ->account_list_catalog s hp other extra bz ->
account_list_catalog s hp parts(fun p=>records p/\extra p)(YGu az bz).
Proof.
intros[L R C A P B] [L' R' C' A' P' B'];constructor.
- intros ad[Known Other]k;apply(YezL s az bz ad k(L ad Known k)(L' ad Other k)).
- intros ad[Known _];exact(R ad Known).
- intros ad k b len[Known _] [(v&n&Z&Low&High)_].
destruct(C ad k v n Known Z)as(x&size&Own&Start&End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len[Known _] [Other _] [(v&n&Z&Low&High)_].
destruct(A ad peer k v n Known Other Z);unfold YU;lia.
- intros ad peer k j[Known _] [Other _]Ne b len q size[(v&n&Z&Low&High)_] [(w&m&Q&Start&End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YU;lia.
- intros ad k b len[Known _] [(v&n&Z&Low&High)_];specialize(B ad k v n Known Z);lia.
Qed.
Theorem YezN {F}(s:state 64 F)hp dir parts other records extra az bz:
YcM s hp dir parts records az ->YcM s hp dir other extra bz ->
YcM s hp dir parts(fun p=>records p/\extra p)(YGu az bz).
Proof.
intros(H&Name&Low&Bounds&Index&Lists)(_&_&_&_&Index' &Lists').
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- exact(YezK s hp dir parts other records extra Index Index').
- exact(YezM s hp parts other records extra az bz Lists Lists').
Qed.
End QEv.

Module Qb6i.
Import Base Classical.
Import words.
Import panSem.
Import QEv QeH Qjz QBf Qdf QaI QqK Qd7 Qem QyQ Qty Qez QkI Qx5 Qaq QPU Qad QY Qae.
Open Scope N_scope.

Theorem YezO {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X out hp privateParts privateRecords privateZones:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YcM s hp dir privateParts privateRecords privateZones ->
YCc X s dir out hp privateParts privateRecords privateZones ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCc X s dir out).
Proof.
intros(T&h&parts&records&zones&old&fresh&index&H&Dir&B&Tx&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)
Private(origin&registry&R&Before&Accounts&Own).
pose proof(proj1 Private)as P;unfold Yo in H,P;rewrite H in P;injection P as<-.
set(rs:=fun p=>records p/\privateRecords p);set(zs:=YGu zones privateZones).
assert(Protect:forall b k,Ycw parts records zones b k ->Ycw parts rs zs b k).
{ intros b k(C&A&Z);split;[exact C|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v&size&Known&Lower&Upper)_];destruct(Z p j v size O Known);unfold YU;lia. }
assert(JoinDir:YcM s h dir parts rs zs)by exact(YezN s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:Yv1 dir rs zs floor).
{ destruct Floor as(Low&FloorRecord&Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q&len&Known&L&U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YAC s h parts rs zs msg).
{ destruct Heat as(C&warm&W&Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Live&Tab);split;[exact Live|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:YkY registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR&PZ);split;[intros p[_ O];exact(PR p O)|].
intros b len(p&j& [_ O] &_&q&size&Z&Low&High).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YU;lia. }
split;[exact T|exists h,parts,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|exists origin,registry,R;auto].
Qed.
End Qb6i.

Module Qb6j.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 QauW Qab Qb2 Qc5 QcX Qfd Qkp Q0Y QauE Q9E Qap Qbo Qay Qaa QpJ Qe5 QdR QatK QatT Q5d.
Lemma YezP {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:
mapped s ->YcM s hp tab segments records zones ->records ad ->
eval s(RField 1(loc "m"))=Some(ValWord ad) ->Ya s(strlit "which")(n2w(YvY k)) ->
Ya s(strlit "esz")(n2w(Yw0 k)) ->Ya s(strlit "idx")idx ->
evaluate(YeE3 false,s)=(Some(panSem.Return rv),t) ->forall a,(forall p len,zones ad k p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir A Read Off Width Id Run a0 Away.
destruct(Ydq _ _ _ _ _(Ymh(YeDu false)eq_refl)Run)as(u&Step&End).
destruct(Yc1 s u None(strlit "bal_list_remove_idx")(YeDt false)Step)as(b&ls&sh&v&fin& (vs&Args&Look&Tick) &Call&Frame&Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(Yw0 k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as<-.
destruct(Yg0 _ _ _ E)as(l& ->).
destruct(Yb5I s _ l E)as(a&Addr&_&Cell);destruct(YAX s _ _ _ Addr)as(p&delta&P&D&Eq).
rewrite Read in P;injection P as<-;change(eval s(loc "which")=Some(ValWord(n2w(YvY k))))in Off;rewrite Off in D;injection D as<-;injection Eq as ->.
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(YeAw s(zones ad k)ad(YvY k)(Yw0 k)l hp
(catalog_lists _ _ _ _ _ Lists ad A k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Lists ad k p len A Z))
as(d&n&cap&Order&Before&Old& (p&len&P&PL&PH) & (q&size&Q&QL&QH) & (Words&Used&Cap&WidthPos&Span&Rest)).
destruct Words as(Data&Count&Capacity).
assert(Small:Yw0 k+32<dimword 64/\ w2n d+n*Yw0 k<=dimword 64)by(change(w2n Yz)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;destruct k;cbn[Yw0]in*;nia).
assert(Diff:a0<>(l+n2w 8)%w).
{ intros Eq;subst a0;specialize(Away p len P);unfold YU in Away;rewrite(Yq l 8)in Away by(pose proof(w2n_lt d);lia);lia. }
assert(Outside:w2n a0+8<=w2n d \/w2n d+n*Yw0 k<=w2n a0).
{ specialize(Away q size Q);unfold YU in Away;nia. }
pose proof(Ye1s entry fin l d n(Yw0 k)v(proj1 M)eq_refl eq_refl Data Count WidthPos(proj1 Small)(proj2 Small)Call a0 Diff Outside)as Keep.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
change(memory(Yl u)a0=memory s a0);rewrite Frame;exact Keep.
Qed.
End Qb6j.

Module Qb6k.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk QauW Qab Qb2 Qc5 QcX Qfd Qkp Q0Y QauE Q9E Qap Qbo Qay Qaa QpJ QdR QauX Quz QF2 QXl Qac Qat9 Qb6j.
Theorem YezQ {F}(s t:state 64 F)hp tab segments records zones k key idx rv:
mapped s ->YcM s hp tab segments records zones ->Ya s(strlit "addr")key ->
Ya s(strlit "which")(n2w(YvY k)) ->Ya s(strlit "esz")(n2w(Yw0 k)) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->forall a,(forall ad p len,records ad ->zones ad k p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir Key Off Width Id Run a0 Away;pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root(YeE5 false)s)Run)
as(vs&b&ls&rt&val&z&last&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[YeDy YeDz extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in*end.
pose proof(Yyj get z _(proj1 M)Call)as Fr.
destruct(YLz _ _ _ Call)as[->|(st&v&Site&LoadedValue& ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[YeDx set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeE4 evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeE1 false))in Tail;cbn[YeE1 YeDx YeE0 evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeE3 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-.
change(memory(Yl t)a0=memory(Yl s)a0);rewrite Exit;change(memory(Yl z)a0=memory(Yl s)a0);now rewrite Fr.
- destruct(Yg0 _ _ _ LoadedValue)as(ad& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn[YeDx set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeE4 evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeE1 false))in Tail;cbn[YeE1 YeDx YeE0 evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeE3 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(YeE3 false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(YeAa s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&Values).
pose proof(YND get z tab key ad records(proj1 M)eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn[YeDx set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(memory(Yl t)a0=memory s a0);rewrite Exit.
transitivity(memory entry a0);[|change(memory(Yl z)a0=memory(Yl s)a0);now rewrite Fr].
refine(YezP entry last hp tab segments records zones k ad idx rv(path_mapped _ _ _ _ M At)
(Yt1 s entry hp tab segments records zones Fr Dir)A _ _ _ _ Tail a0(fun p len Z=>Away ad p len A Z)).
+cbn[eval loc];rewrite Row;reflexivity.
+unfold Ya;rewrite Local by discriminate;exact Off.
+unfold Ya;rewrite Local by discriminate;exact Width.
+unfold Ya;rewrite Local by discriminate;exact Id.
Qed.
End Qb6k.

Module Qb6l.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiH Qpv QrJ Qpq QPP QW2 Qkj Qaxj Qad Qio Qfj Qae Qaq QaO Qas QyQ Qx5 QBf QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Theorem YezR {F} X Y(origin s t:state 64 F)hp top rows R out dir ks ns ord half parts records zones:
Yfd X origin s hp rows R out ->YkY rows R records zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->sourceBase<=w2n dir ->
accounts_at s hp dir(YuZ rows R X)(YFM rows)ks ns ord half ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n a,YuZ rows R(fun _ _=>False)b n ->YB b n a ->memory t a=memory s a) ->
(forall b n a,YtE dir ks ns ord(2*half)24 b n ->YB b n a ->memory t a=memory s a) ->
YeNB Y top rows R ->
YvH(YuZ rows R Y)dir 24 ks ns ord(2*half) ->
YCc Y t dir out top parts records zones.
Proof.
intros((G&_&_) &Reg)Private Acc Low AT H Al Span Dom Byte Name Keep Table Sep DirSep.
assert(Empty:Y8L(fun _ _=>False)s s hp rows R).
{ split;[exact G|split;intros b n Bad;contradiction]. }
pose proof(YeNg(fun _ _=>False)s s t hp top rows R Empty(proj1 Span)Dom Byte Keep)as After.
exists t,rows,R;split;[split|split;[|exact Private]].
- split;[exact(proj1 After)|split;[exact Sep|intros b n a O W;reflexivity]].
- apply(regions_kept s t hp top R out Reg H Al Span);intros b n a L C;exact(Keep b n a(or_introl L)C).
- split;[rewrite Name;exact Acc|split;[exact Low|]];apply(Y2g t top dir _ _ ks ns ord half).
exact(Y8N s t hp top dir _ _ _ _ ks ns ord half AT(proj1 Span)Dom Byte Table DirSep(fun _ V=>V)).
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk QauW Qab Qb2 Qc5 QcX Qfd Qkp Q0Y QauE Q9E Qap Qbo Qay Qaa QpJ QdR QauX Quz QF2 QXl Qac Qat9 Qb6j Qb6k QOS Qb6l QBf Qx5 Qpq QrJ Qpv QPP Qas Q5d QaO QauY Q2w QBv Qfj Qnq.
Theorem YezS {F} X(origin s:state 64 F)hp dir registry R out parts records zones:
Yfd X origin s hp registry R out ->Yjg s hp dir registry R X ->
YkY registry R records zones ->YcM s hp dir parts records zones ->
let kept:=fun rec r=>registry rec r/\records rec in
Yfd X origin s hp kept R out/\ Yjg s hp dir kept R X/\YkY kept R records zones.
Proof.
intros((Group&Sep&Frozen) &Regions) (Name&Base&Accounts)Private(_&_&_&_&Index&Lists)kept.
assert(Sub:forall b n,YuZ kept R X b n ->YuZ registry R X b n).
{ intros b n[L|[L|(rec&r& (Row&Member) &Layout)]];[now left|right;now left|right;right;exists rec,r;auto]. }
split.
- split;[split|exact Regions].
+destruct Group as(Each&Pair);split;[intros rec r(Row&_);exact(Each rec r Row)|intros rec r ptr q(Row&_) (Other&_);exact(Pair rec r ptr q Row Other)].
+split;[|exact Frozen]. intros b n Xb;destruct(Sep b n Xb)as(Floor&Width&End&Ap&Rows).
split;[exact Floor|split;[exact Width|split;[exact End|split;[exact Ap|]]]];intros rec r(Row&_);exact(Rows rec r Row).
- split;[split;[exact Name|split;[exact Base|]]|].
+destruct(YJO s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
apply(Y2g _ _ _ _ _ ks ns ord half).
destruct AT as[(Ly&H&Empty&Min&K&Nn&O&End&S)|
(pos&next&S&Ready&Nx&Eq&Min&K&Nn&O&End&nodes&last&Ns&Last&Vals)].
*left;do 8(split;[assumption|]);intros b n B;exact(S b n(Sub b n B)).
*right;exists pos,next;split;[intros b n B;exact(S b n(Sub b n B))|].
do 8(split;[assumption|]).
destruct(YezJ s hp dir parts records Index)as(nodes' &last' &N' &L' &Alloc).
destruct N' as(_&N'),L' as(_&L');rewrite(proj2 Ns)in N';injection N' as<-;rewrite(proj2 Last)in L';injection L' as<-.
exists nodes,last;split;[exact Ns|split;[exact Last|]].
intros i v I Tag Value;destruct(Vals i v I Tag Value)as(r&Row);exists r;exact(conj Row(Alloc i v I Tag Value)).
+intros c k[List|(rec&r& (Row&_) &Seg)];apply(Private c k);[now left|right;exists rec,r;auto].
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk QauW Qab Qb2 Qc5 QcX Qfd Qkp Q0Y QauE Q9E Qap Qbo Qay Qaa QpJ QdR QauX Quz QF2 QXl Qac Qat9 Qb6j Qb6k QOS Qb6l QBf Qx5 Qpq QrJ Qpv QPP Qas Q5d QaO QauY Qb6m Qhv QA2 QdV Qww Qcp.
Theorem YezT {F} X(s t:state 64 F)hp top dir out parts records zones more rs zs ad kind:
YCc X s dir out hp parts records zones ->YcM s hp dir parts records zones ->
YcM t top dir more rs zs ->Yo4 hp parts records zones more rs zs ->
aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->records ad ->
(forall a,w2n a+8<=w2n hp ->(forall p len,zones ad kind p len ->YU a 8 p len) ->memory t a=memory s a) ->
YCc X t dir out top more rs zs.
Proof.
intros(origin&rows&R&Before&AI&Private)Dir Final(_&GrowRecords&GrowZones)Al Span Dom Byte Rec Keep.
destruct(YezS X origin s hp dir rows R out parts records zones Before AI Private Dir)as(Group& (Name&Base&Accounts) &Apart).
set(registry:=fun rec r=>rows rec r/\records rec)in*.
destruct(YJO s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
assert(Below:forall b n,YuZ registry R(fun _ _=>False)b n ->w2n b+n<=w2n hp).
{ intros b n[L|[[]|(rec&r&Member&Seg)]];[exact(proj2(proj2(proj1(proj2 Group)b n L)))|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_&_& (_&Ready&_) &_&_&End).
destruct Seg as[S|(-> & ->)];[exact(proj2(proj2(YBL s hp r b n Ready S)))|exact End]. }
assert(NewApart:YkY registry R rs zs).
{ intros b n S;pose proof(Apart b n S)as(OldR&OldZ).
assert(B:w2n b+n<=w2n hp)by(apply Below;destruct S as[L|(p&r&M&T)];[now left|right;right;exists p,r;auto]).
split;[intros p P;destruct(GrowRecords p P);[apply OldR;assumption|right;lia]|intros p len P;destruct(GrowZones p len P);[apply OldZ;assumption|right;lia]]. }
refine(YezR X X origin s t hp top registry R out dir ks ns ord half more rs zs Group NewApart Name Base AT(proj1 Final)Al Span Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _ _ _).
- intros b len a Phys Cell;apply Keep;[specialize(Below b len Phys);unfold YB in Cell;lia|].
intros p size Zone;assert(Seg:YU p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Apart b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- exact(proj2(Apart b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad kind p size(proj2 Member)Rec Zone)as A;unfold YU in*;lia. }
unfold YB in Cell;unfold YU in*;lia.
- intros b len a Seg Cell;apply Keep.
+destruct(YVx s hp dir _ _ ks ns ord half b len AT Seg)as(keys&nodes&order&pos&cap&Ly&End&_&_&_&Piece).
pose proof(QA2.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold YB in Cell;lia.
+intros p size Zone;pose proof(Yez0 s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold YB in Cell;unfold YU in*;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L&W&End&Diff&Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb6n.

Module Qb6o.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 QauW Qab Qb2 Qc5 QcX Qfd Qkp Q0Y QauE Q9E Qap Qbo Qay Qaa QpJ Qe5 QdR QatK QatT Q5d QatG Qatg Qat1.
Lemma YezU {F}(s:state 64 F)hp parts records zones ad k l a:
account_list_catalog s hp parts records zones ->records ad ->Yj s ad(YvY k)=Word l ->
w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YU a 8 p len) ->
exists d n cap,YBv s l d hp n cap(Yw0 k)(YiB a(memory s a)).
Proof.
intros Cat Rec Cell Old Away.
destruct(YeAw s(zones ad k)ad(YvY k)(Yw0 k)l hp
(catalog_lists _ _ _ _ _ Cat ad Rec k)Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Cat ad k p len Rec Z))
as(d&n&cap&Order&Before&Bound& (p&len&P&PL&PH) & (q&size&Q&QL&QH) & (Words&Used&Cap&Width&Span&Rest)).
exists d,n,cap;do 5(split;[assumption|]);intros x Own;change(x=a)in Own;subst x;split;[exact Old|split].
- destruct(Away q size Q);unfold outside_bytes;[left|right];lia.
- intros off In Eq;assert(Small:off<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia).
change(a=(l+n2w off)%w)in Eq;specialize(Away p len P);rewrite Eq in Away;unfold YU in Away;rewrite Yq in Away by(pose proof(w2n_lt d);lia);lia.
Qed.
Theorem YezV {F}kind(s t:state 64 F)hp tab parts records zones ad k l idx rv:
YcM s hp tab parts records zones ->records ad ->Yj s ad(YvY k)=Word l ->YeAK kind=Yw0 k ->
mapped s ->w2n hp<=w2n Yz ->eval s(YeAL kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
evaluate(Y3S kind,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros(H&Name&Floor&Bounds&Index&Cat)Rec Slot W M Hi Arg Id V Run a Old Away.
destruct(YezU s hp parts records zones ad k l a Cat Rec Slot Old Away)as(d&n&cap&Layout).
rewrite<- W in Layout;exact(YeAr kind s t l d hp n cap _ idx rv M H Hi Arg Id V Layout Run a eq_refl).
Qed.
Theorem YezW {F}(s t:state 64 F)hp tab parts records zones ad l idx val rv:
YcM s hp tab parts records zones ->records ad ->Yj s ad 24=Word l ->mapped s ->w2n hp<=w2n Yz ->
Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(Ye5t,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad NonceList p len ->YU a 8 p len) ->memory t a=memory s a.
Proof.
intros(H&Name&Floor&Bounds&Index&Cat)Rec Slot M Hi Local Id V Run a Old Away.
destruct(YezU s hp parts records zones ad NonceList l a Cat Rec Slot Old Away)as(d&n&cap&Layout).
exact(YeBU s t hp l idx val rv d n cap _ M H Hi Local Id V Layout Run a eq_refl).
Qed.
End Qb6o.

Module Qb6p.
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
Import Q0I Qpv QrJ QU QW2 QQ Qab QcI Qac QN QT QJ Qaf Qaa Qb2 Qaq Qae Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QauV Qkp Qzz Qhv Qdf QbR QG Qfd.
Local Abbreviation Yw1:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Q0I.loc "ad";Const(n2w 0)]))YT3).
Import Qas QY Qb6Q Qb6P Qb6Y Qb6Z Qx5 QBf Qb6W.
Theorem YezX {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh guestFn_bal_ensure_account)s ->
YCc X s acc out hp segments records zones ->YcM s hp acc segments records zones ->
Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b n,segments b n/\YB b n a) ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists top more rs zs,YCc X t acc out top more rs zs/\ YcM t top acc more rs zs/\
rs ptr/\Yo4 hp segments records zones more rs zs/\Y6I s t segments/\w2n hp<=w2n top.
Proof.
intros M Base Root(origin&rows&R&Inv&AI&Apart)Cat Key Fit QC Run.
destruct(Yez7 X origin s t hp rows R out acc key ptr Inv AI(path_mapped _ _ _ _ M Root)Key(Yez4 s hp acc segments records zones key Cat QC)Fit Run)as(top&nextrows&Class&Le&Inc&Selected&Ig&Ag).
pose proof(proj2 Inv)as(_&_&_&_&_&H&Al&Limit).
destruct(Yeyt initial s t hp acc segments records zones key ptr M Base Root Cat Al Limit Key QC Fit Run)
as(stop&more&rs&zs&AS&Span&Rec&Ext&Agree&Growth&Private&Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_&_&_&_&_&Ph&_);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists stop,more,rs,zs;split;[exists origin,nextrows,R|];repeat(split;[assumption|]).
exact(Yez9 X origin s t hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart).
exact Le.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw Qat5 Qat7 QnQ Qat8 Qat9 Qit Qdf QatY QatE Qatk Qatl QauV Qkp Qfd Qc5 Qbf Qhv.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_&&_)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qb6p QBf Qpv QPP QrJ Qas.
Lemma YezY {F} X(s t:state 64 F)hp tab out parts records zones:
Yl t=Yl s ->YCc X s tab out hp parts records zones ->
YCc X t tab out hp parts records zones.
Proof.
intros Frame(origin&rows&R&Group&Accounts&Private);exists origin,rows,R.
split;[exact(Yqt X origin s t hp rows R out Frame Group)|split;[|exact Private]].
change(Yjg(Yl t)hp tab rows R X);rewrite Frame;exact Accounts.
Qed.
Theorem YezZ {F}(start s t:state 64 F)q hp tab segments records zones key rv X out:
let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
YCc X s tab out hp segments records zones ->YcM s hp tab segments records zones ->
Ya s(strlit "addr")key ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached QG.entry_call start q caller/\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
Ya caller(strlit "ad")ptr/\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\rs ptr/\Yo4 hp segments records zones more rs zs/\YcM caller stop tab more rs zs/\YCc X caller tab out stop more rs zs.
Proof.
intros root M Base Enter Storage Dir Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs&b&ls&rt&val&mid&last&Args&Look&At&Call&Post&Tail&Exit&Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:YcM entry hp tab segments records zones)by(exact(Yt1 s entry hp tab segments records zones eq_refl Dir)).
destruct(YezX X start entry mid hp out tab key ptr segments records zones M Base At
(YezY X s entry hp tab out segments records zones eq_refl Storage)D eq_refl Fit Query Call)
as(stop&more&rs&zs&NextStorage&After&Member&Progress&Agree&Le).
pose proof NextStorage as(org&rr&regions&G&_).
pose proof(proj2 G)as(_&_&_&_&_&H&Align&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaS|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj(conj Le Hi)(conj Member(conj Progress(conj(Yt1 mid caller stop tab more rs zs eq_refl After)(YezY X mid caller stop tab out more rs zs eq_refl NextStorage)))))).
Qed.
End Qb6q.

Module Qb6r.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbK Qdo QaS Qgh Qib Qat1 QarP.
Definition Yeza:=map strlit["memcpy";"lst_push";"lst_upsert_idx"].
Definition Yezb:=fold_left Yqa Yeza YL4.
Lemma Yezc {F}kind:@Y6T YEA F(Y3S kind).
Proof.
refine(YpB _ Y8B Yezb _ _ _).
- exact(Yoz Yqa(@Yso YEA F)
(@YCx YEA Y8B F)Yeza YL4 Ybk8).
- destruct kind;vm_compute;reflexivity.
Qed.
Lemma Yezd {F}:@Y6T YEA F Ye5t.
Proof.
refine(YpB _ Y8B Yezb _ _ _).
- exact(Yoz Yqa(@Yso YEA F)
(@YCx YEA Y8B F)Yeza YL4 Ybk8).
- vm_compute;reflexivity.
Qed.
End Qb6r.

Module Qb6s.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QauW Qab Qb2 Qc5 QdR QcX Qfd.
Definition account_row_pair kind k:=(kind=BalanceRow/\k=BalanceList) \/(kind=CodeRow/\k=CodeList).
Import Qhv.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:
account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y3S kind,s)=(Some(panSem.Return rv),t) ->
exists l,eval s(YeAL kind)=Some(ValWord l) /\Yj s ptr(YvY k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&mid&last&Args&Rest).
change(extra.OPT_MMAP(eval s)[YeAL kind;Const(n2w(YeAK kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(YeAL kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(Yg0 _ _ _ E)as(l& ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YKK s _ _ l E)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-;exact Cell.
Qed.
Import Qb6n Qb6o Qb6q Qb6r QBf Qpv Qib.
Theorem Yeze {F}kind k(start s t:state 64 F)hp tab segments records zones key idx rv X out:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh(YeAJ kind))s ->
YCc X s tab out hp segments records zones ->YcM s hp tab segments records zones ->
Ya s(strlit "addr")key ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yh(YeAJ kind),s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yz/\Yo4 hp segments records zones more rs zs/\YcM t stop tab more rs zs/\YCc X t tab out stop more rs zs.
Proof.
intros Pair M Base At Storage Dir Key Query Fit I V Run.
assert(Body:Yh(YeAJ kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y3S kind))by(destruct Pair as[(-> &_)|(-> &_)];reflexivity).
rewrite Body in At,Run.
destruct(YezZ start s t(Y3S kind)hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l&Arg&Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> &_)|(-> &_)].
- destruct V as(w&Val&Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c&len&C&L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(YeBb kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop&more&fresh&Room&Second&End).
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(Yezc kind caller last _ Ms(ex_intro _ mid(conj(proj1 Next)Align))Tail Logic.I)as(h&PH&AH).
assert(P:Yo last stop)by exact(proj1 End);unfold Yo in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(YezT X caller last mid stop tab out seg rs zs more rs fresh ptr k SLayout Next End Second AH Room Dom Byte Member
(YezV kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)Ms(proj2 Grow)Arg Id Values Tail))as After.
exists stop,more,rs,fresh;split;[lia|split;[eapply YeBM;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(Yt1 last t stop tab more rs fresh Exit End)|exact(YezY X last t stop tab out more rs fresh Exit After)].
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QauW Qab Qb2 Qc5 QdR QcX Qfd Qbf QarP QaN Qhv Qb6n Qb6o Qb6q Qb6r QBf Qpv Qib.
Theorem Yezf {F}(start s t:state 64 F)hp tab segments records zones key idx val rv X out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_nonce_change)s ->
YCc X s tab out hp segments records zones ->YcM s hp tab segments records zones ->
Ya s(strlit "addr")key ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yz/\Yo4 hp segments records zones more rs zs/\YcM t stop tab more rs zs/\YCc X t tab out stop more rs zs.
Proof.
intros M Base At Storage Dir Key Query Fit I V Run.
destruct(YezZ start s t _ hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&Read&Rest& ->);destruct(Yg0 _ _ _ Read)as(l& ->).
destruct(YKK caller _ _ l Read)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in*end.
assert(Same:Yl scan=Yl caller)by reflexivity.
assert(D:YcM scan mid tab seg rs zs)by(exact(Yt1 caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx/\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(YeBc scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest)
as(stop&more&fresh&Room&Second&End).
pose proof(YezY X caller scan mid tab out seg rs zs Same SLayout)as Ss.
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(Yezd scan u _ Ms(ex_intro _ mid(conj(proj1 D)Align))Rest Logic.I)as(h&PH&AH).
assert(P:Yo u stop)by exact(proj1 End);unfold Yo in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
pose proof(YezT X scan u mid stop tab out seg rs zs more rs fresh ptr NonceList Ss D End Second AH Room Dom Byte Member
(YezW scan u mid tab seg rs zs ptr l idx val rv D Member Cell Ms(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest))as After.
assert(Frame:Yl t=Yl u)by(rewrite Exit;reflexivity).
exists stop,more,rs,fresh;split;[lia|split;[eapply YeBM;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(Yt1 u t stop tab more rs fresh Frame End)|exact(YezY X u t stop tab out more rs fresh Frame After)].
Qed.
End Qb6t.

Module Qb6u.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk QauW Qab Qb2 Qc5 QcX Qfd Qkp Q0Y QauE Q9E Qap Qbo Qay Qaa QpJ QdR QauX Quz QF2 QXl Qac Qat9 Qb6j Qb6k QOS Qb6l QBf Qx5 Qpq QrJ Qpv QPP Qas Q5d QaO QauY.
Theorem Yezg {F} X(origin s t:state 64 F)hp dir registry R out parts records zones k key idx rv:
Yfd X origin s hp registry R out ->Yjg s hp dir registry R X ->
YkY registry R records zones ->(forall rec r,registry rec r ->records rec) ->
mapped s ->YcM s hp dir parts records zones ->Ya s(strlit "addr")key ->
Ya s(strlit "which")(n2w(YvY k)) ->Ya s(strlit "esz")(n2w(Yw0 k)) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
YcM t hp dir parts records zones/\YCc X t dir out hp parts records zones.
Proof.
intros Group(Name&Base&Accounts)Private Back M Dir Key Off Width Id Run.
pose proof(YeEg s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run)as Final.
split;[exact Final|].
destruct(YJO s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj2 Group)as(_&_&_&_&_&H&Al&Lim).
refine(YezR X X origin s t hp hp registry R out dir ks ns ord half parts records zones Group Private Name Base AT(proj1 Final)Al ltac:(lia)Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final)))_ _(proj1(proj2(proj1 Group)))_).
- intros b len a Phys Cell;apply(YezQ s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
assert(Seg:YU p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Private b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- exact(proj2(Private b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad k p size(Back rec r Member)Rec Zone)as A.
unfold YU in*;lia. }
unfold YB in Cell;unfold YU in*;lia.
- intros b len a Seg Cell;apply(YezQ s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
pose proof(Yez0 s hp dir _ _ ks ns ord half parts records zones b len ad k p size AT Seg Dir Rec Zone)as Away.
unfold YB in Cell;unfold YU in*;lia.
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk QauW Qab Qb2 Qc5 QcX Qfd Qkp Q0Y QauE Q9E Qap Qbo Qay Qaa QpJ QdR QauX Quz QF2 QXl Qac Qat9 Qb6j Qb6k QOS Qb6l QBf Qx5 Qpq QrJ Qpv QPP Qas Q5d QaO QauY Qb6u Qb6m.
Theorem Yezh {F} X(s t:state 64 F)hp dir out parts records zones k key idx rv:
YCc X s dir out hp parts records zones ->mapped s ->YcM s hp dir parts records zones ->
Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(YvY k)) ->
Ya s(strlit "esz")(n2w(Yw0 k)) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
YcM t hp dir parts records zones/\YCc X t dir out hp parts records zones.
Proof.
intros(origin&rows&R&Group&Accounts&Private)M Dir K O W I Run.
destruct(YezS X origin s hp dir rows R out parts records zones Group Accounts Private Dir)as(G&A&P).
exact(Yezg X origin s t hp dir(fun rec r=>rows rec r/\records rec)R out parts records zones k key idx rv G A P(fun rec r E=>proj2 E)M Dir K O W I Run).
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ QarQ Q6u Qdf QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QauW Qab Qb2 Qc5 QdR QcX Qfd QauY QauZ Qaua Qhv Qauc Qaf QbO Qasb QauO Qb6s Qb6t Qb6v QBf Qpv.
Theorem Yezi {F}(start before s t:state 64 F)cmd hp tab segments records zones rv X out:
List.In cmd Y0m ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo before ->
reached Ybo before cmd s ->YCc X s tab out hp segments records zones ->YcM s hp tab segments records zones ->
(forall key,Ya s(strlit "addr")key ->(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) /\w2n key+20<=dimword 64) ->
evaluate(cmd,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yz/\Yo4 hp segments records zones more rs zs/\YcM t stop tab more rs zs/\YCc X t tab out stop more rs zs.
Proof.
intros Choices M Base Start At Storage Dir Query Run.
pose proof(YP _ _(proj1 M)_ _ Start)as C;pose proof(Yn _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEn before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(Yeze BalanceRow BalanceList start s t hp tab segments records zones key idx rv X out(or_introl(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeEo before s C At)as(key&idx&v&K&I&V);destruct(Query key K)as(Q&Fit).
exact(Yezf start s t hp tab segments records zones key idx v rv X out M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeEp before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(Yeze CodeRow CodeList start s t hp tab segments records zones key idx rv X out(or_intror(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run).
- destruct(YeEq before s C At)as(key&idx&K&I).
destruct(YeER before s C At)as(off&width&Shape&O&W).
pose proof Storage as(org&rr&reg&Group&_);pose proof(proj2 Group)as(_&_&_&_&_&H&Al&High).
exists hp,segments,records,zones;split;[lia|split;[apply Y2J|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(Yezh X s t hp tab out segments records zones BalanceList key idx rv)|apply(Yezh X s t hp tab out segments records zones NonceList key idx rv)|apply(Yezh X s t hp tab out segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qb6w.

Module Qb6x.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QCE QaW Qbb QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH Qjz QBf Qb6i Qb6w QaQ Qbt Qbj QaR Qayt.
Theorem Yezj {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
forall spec,List.In spec tx_rows ->forall h r,Yo u h ->Ybe u h r ->Yj u tx(record_offset spec)=Word(Yx r) ->
forall top q,Yo z top ->Ybe z top q ->Yj z tx(record_offset spec)=Word(Yx q) ->q=r.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
intros spec Member h r Ph R Slot top q Pt Q SlotT.
destruct(Ybl u tx _ _ spec T Member)as(xs&row&ys&Eq&Bind&W&Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ident:r=row)by(apply(Ya7 u h hp r row R(proj1(proj1 G row InR)));pose proof(proj2 Bind)as Fd;change(Yj u tx(record_offset spec)=Word(Yx row))in Fd;congruence).
subst row.
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(Yeb7 u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YkD u z hp stop _ _ G(proj1 Grow)Dom Byte(fun item base size a I S=>Keep base size a(Sep item I base size S)))as Final.
apply(Ya7 z top stop q r Q(proj1(proj1 Final r InR))).
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in Member;repeat destruct Member as[<-|Member];cbn;try lia;contradiction).
assert(Fd:Yj z tx(record_offset spec)=Yj u tx(record_offset spec)).
{ unfold Yj;apply(Keep tx 72);[exact(proj1(proj2 Regions))|].
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
congruence.
Qed.
End Qb6x.

Module Qb6y.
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
Theorem Yezk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop rv:
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in
(exists holder tab key,YDA s transaction_code holder tab key) ->mapped s ->
Y7 s bs tx msg fence first owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
Yoa s t tx/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros base owns Entry M Tables Run.
pose proof(Yp3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct Entry as(holder&tab&key&Owner&_&Field&T&K&V).
change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord holder))in Owner;rewrite Ts in Owner;injection Owner as<-.
set(spec:=Build_record_table 40 52 56 8).
assert(InSpec:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl s tx _ _ spec Fresh InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
change(Yj s tx 40=Word tab)in Field;change(Yj s tx 40=Word(Yx q))in Slot;rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Ykj s t hp q key(n2w 1)rv Ready H Max M T K V Run b len a L W Hi(proj1(Yfg _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybl s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yj s tx 16=Word(Yx r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
pose proof(YeoY s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp spec peer q r R H InSpec InP ltac:(discriminate)Slot Ready Other Good)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YZ r(Yx r)88)by(left;auto).
destruct(YcA s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yj;eapply(Ykj s t hp q key(n2w 1)rv Ready H Max M T K V Run(Yx r)88 _ Low Len Hi(proj1(Yfg _ _)Apart _ _ Seg)).
unfold YB;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb6y.

Module Qb6z.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Theorem Yezl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yaj bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros base owns key M Sk(Before&After)Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->
registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(YebA u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B);intros a _;now rewrite Mem. }
destruct(YeDU s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YebA s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Yk9 u mid 40 "k" tx(Yx q)key(proj1 Mu)Ts Slot K Mark)
as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yrx u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yx q)).
{ change(Yj(Yl en)tx 40=Word(Yx q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,Ycy key(record_key_size spec)a ->exists b len,Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YB;rewrite(Yns key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(Yer8 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yx q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val Ev)as Done.
pose proof(Yrx fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Qb6z.

Module Qb70.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy.
Theorem Yezm {F}(s t:state 64 F)hp tx key r rv:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 40(Yx r) ->Ybe s hp r ->
(forall b n,YZ r b n ->YU key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
forall b n a,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YU b n key 52 ->
(forall c k,YZ r c k ->YU b n c k) ->YB b n a ->memory t a=memory s a.
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain&Slot)Ready Sep Run.
destruct(YeDU s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- pose proof(f_equal snd Same:globals t=globals s)as Gl;split;[exists hp;split;[unfold Yo;now rewrite Gl|auto with*]|split;[now rewrite Gl|]];intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yan u tx 40(Yx r)).
{ split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yk9 u mid 40 "k" tx(Yx r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)
as(en&fin&ret&Tab&Key&Val&Entry&Ev&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(P:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;change(Yo u hp);unfold Yo;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Row:Ybe en hp r).
{ destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yly s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YB in Cell;unfold YU in Sep;lia. }
pose proof(f_equal snd Final:globals t=globals mid)as GT.
pose proof(f_equal(@globals 64 F)Exit:globals mid=globals fin)as GM.
pose proof(f_equal(@globals 64 F)Entry:globals en=globals u)as GE.
destruct(YGk(w2n hp)en fin _ Me(ex_intro _ hp(conj P(conj(N.le_refl _)Hi)))Ev Logic.I)as(top&Pt&Span).
destruct(YYn en fin _ Me(ex_intro _ hp(conj P Al))Ev Logic.I)as(h&Ph&Ah).
rewrite Pt in Ph;injection Ph as<-.
split;[exists top;split;[unfold Yo;now rewrite GT,GM|auto]|split].
+rewrite GT,GM;transitivity(FLOOKUP(globals en)(strlit "bal_accounts"));[exact(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Ev)|now rewrite GE,G].
+intros b n a Low Width End Away Apart Cell;rewrite E,Z.
transitivity(memory en a);[|rewrite A;apply Write;unfold YB in Cell;unfold YU in Away;lia].
apply(Ykj en fin hp r key(n2w 1)ret Row P Hi Me Tab Key Val Ev b n a Low Width End);[|exact Cell].
apply(proj1(Yfg(fun c k=>c=b/\k=n)r));[intros c k x len[-> ->]In;exact(Apart x len In)|auto].
Qed.
End Qb70.

Module Qb71.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiH Qpv QrJ Qpq QPP QW2 Qkj Qaxj Qad Qio Qfj Qae Qaq QaO Qas QyQ Qx5 QBf QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qb6l Qay3 QdV Qje Qdf QaI QQ Qb6i QeH Qjz.
Definition Yezn {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=
YePE rows R(fun _ _=>False)dir ks ns ord half b len \/Yeo s hp dir parts records zones b len.
End Qb71.

Module Qb72.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiH Qpv QrJ Qpq QPP QW2 Qkj Qaxj Qad Qio Qfj Qae Qaq QaO Qas QyQ Qx5 QBf QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qb6l Qay3 QdV Qje Qdf QaI QQ Qb6i QeH Qjz Qb71 QOS Qcp.
Lemma Yezo {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out:
Yfd X origin s hp rows R out ->accounts_at s hp dir(YuZ rows R X)(YFM rows)ks ns ord half ->
YcM s hp dir parts records zones ->
forall b len,Yezn s hp dir rows R ks ns ord half parts records zones b len ->
88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros Group AT Dir b len[[Region|Table]|Piece];[| |exact(Ync s hp dir parts records zones Dir b len Piece)].
- destruct Region as[L|[[]|(rec&r&Member&Seg)]];[exact(proj1(proj2 Group)b len L)|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_&_& (_&Ready&_) &_&Low&End).
destruct Seg as[S|(-> & ->)];[exact(YBL s hp r b len Ready S)|lia].
- destruct(YVx s hp dir _ _ ks ns ord half b len AT Table)as(ks' &ns' &ord' &pos&cap&Ly&End&Min&_&_&Seg).
pose proof(QA2.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
destruct Dir as(_&_&Floor&_);destruct Ly as((Tn&No&_) &Tk&Kn&_);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yezp {F} X(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=Yezn s hp dir rows R ks ns ord half parts records zones in
Yfd X origin s hp rows R out ->YkY rows R records zones ->
YcM s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(YuZ rows R X)(YFM rows)ks ns ord half ->
(exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->Yb8 keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YdN t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCc X t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top&H&Al&Span)Keep Dom Byte Name Tables.
assert(Done:YcM t top dir parts records zones).
{ refine(Ypj s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(YezO t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns X out top parts records zones Tables Done).
refine(YezR X X origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(proj1(proj2(proj1 Inv))b len P)as(L&W&End&Diff&Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_&_&_&_&_&_&_&_&Sep)|(p&next&Sep&_)];exact Sep.
Qed.
End Qb72.

Module Qb73.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiH Qpv QrJ Qpq QPP QW2 Qkj Qaxj Qad Qio Qfj Qae Qaq QaO Qas QyQ Qx5 QBf QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qb6l Qay3 QdV Qje Qdf QaI QQ Qb6i QeH Qjz Qb71 QOS Qcp Qem QCX.
Lemma Y4c {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out p size:
Yfd X origin s hp rows R out ->accounts_at s hp dir(YuZ rows R X)(YFM rows)ks ns ord half ->
YcM s hp dir parts records zones ->X p size ->Ycw parts records zones p size ->
forall b len,Yezn s hp dir rows R ks ns ord half parts records zones b len ->YU b len p size.
Proof.
intros Group AT Dir Xp(Cover&Rec&Zones)b len[[Region|Table]|Piece].
- destruct(proj1(proj2(proj1 Group))p size Xp)as(_&_&_&Lists&Rows).
destruct Region as[L|[[]|(ad&r&Member&Seg)]].
+destruct(Lists b len L);unfold YU;auto.
+destruct(Rows ad r Member)as(S&A);destruct Seg as[T|(-> & ->)];[specialize(S b len T)|];unfold YU in*;tauto.
- exact(YI4 s hp dir _ _ _ b len p size(Y2g _ _ _ _ _ ks ns ord half AT)
(YVx s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Xp))).
- exact(YBW s hp dir parts records zones p size(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rec Zones b len Piece).
Qed.
End Qb73.

Module Qb74.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiH Qpv QrJ Qpq QPP QW2 Qkj Qaxj Qad Qio Qfj Qae Qaq QaO Qas QyQ Qx5 QBf QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qb6l Qay3 QdV Qje Qdf QaI QQ Qb6i QeH Qjz Qb71 QOS Qcp Qb72.
Definition Yezq(hp top:word 64)(X Y:word 64->N->Prop):=
forall b len,Y b len ->X b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n top).
Theorem Yezr {F} X(Y:word 64->N->Prop)(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=Yezn s hp dir rows R ks ns ord half parts records zones in
Yfd X origin s hp rows R out ->YkY rows R records zones ->
YcM s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(YuZ rows R X)(YFM rows)ks ns ord half ->
(exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->Yb8 keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall top,Yo t top ->Yezq hp top X Y) ->
YdN t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCc Y t dir out).
Proof.
intros keep Inv Private Dir Base M AT(top&H&Al&Span)Keep Dom Byte Name Tables Ext.
assert(Growth:forall b len,Y b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n top/\(X b len \/w2n hp<=w2n b)).
{ intros b len S;destruct(Ext top H b len S)as[Old|(Fresh&L&W&E)];[|exact(conj L(conj W(conj E(or_intror Fresh))))].
destruct(proj1(proj2(proj1 Inv))b len Old)as(L&W&E&_);split;[exact L|split;[exact W|split;[lia|now left]]]. }
assert(Done:YcM t top dir parts records zones).
{ refine(Ypj s t hp top dir parts parts records zones Dir M Dom Byte H(proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(YezO t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y out top parts records zones Tables Done).
refine(YezR X Y origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private(proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(Growth b len P)as(L&W&End&Case);split;[exact L|split;[exact W|split;[exact End|]]];destruct Case as[Old|Fresh];cycle 1.
+split.
*intros c k Slice;pose proof(Yezo X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl(or_introl Slice))));unfold YU;lia.
*intros rec r Row;split.
-- intros c k Seg;assert(V:YuZ rows R(fun _ _=>False)c k)by(right;right;exists rec,r;auto).
pose proof(Yezo X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k(or_introl(or_introl V)));unfold YU;lia.
-- assert(V:YuZ rows R(fun _ _=>False)rec 24)by(right;right;exists rec,r;auto).
pose proof(Yezo X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir rec 24(or_introl(or_introl V)));unfold YU;lia.
+exact(proj2(proj2(proj2(proj1(proj2(proj1 Inv))b len Old)))).
- apply Y8i;intros b len[Slice|[Yb|Row]]c k Seg;pose proof(YeNn s hp dir _ _ ks ns ord half Base AT c k Seg)as(L&W&E&Sep).
+exact(Sep b len(or_introl Slice)).
+destruct(Growth b len Yb)as(_&_&_& [Old|New]);[exact(Sep b len(or_intror(or_introl Old)))|unfold YU;lia].
+exact(Sep b len(or_intror(or_intror Row))).
Qed.
End Qb74.

Module Qb75.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb5W Qb9 Qcj Qato Qa5.
Theorem Yezs {F}(s t:state 64 F)hp top tx key r q rv owns:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 40(Yx r) ->
YaB s hp r ->YaB t top q ->Yx q=Yx r ->
Yav owns r ->(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall a,Ycy key(Yau r)a ->exists b n,owns b n/\YB b n a) ->
w2n key+Yau r<=dimword 64 ->(forall b n,YZ r b n ->YU key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros M H Al Hi Sk Gap Fit Ts(Domain&Slot)Ready FinalReady Same Away Bounds Query KeyFit Sep Run.
destruct(YeDU s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- left;apply(Ya7 s top hp q r);[|exact(YaQ _ _ _ Ready)|exact Same].
apply YaQ;exact(YewI t s(eq_sym(f_equal fst Data))(eq_sym Dom)(eq_sym Byte)top q FinalReady).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:Yan u tx 40(Yx r)).
{ split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yk9 u mid 40 "k" tx(Yx r)key(proj1 Mu)ltac:(now rewrite G)SlotU K Mark)
as(en&fin&ret&Tab&Key&Val&Entry&Ev&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(P:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;change(Yo u hp);unfold Yo;now rewrite G).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
assert(R:YaB en hp r).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s en hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal(@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold YB in Cell;unfold YU in Sep;lia. }
assert(Q:YaB fin top q).
{ change(YaB(Yl fin)top q);rewrite<-Exit;change(YaB mid top q).
exact(YewI t mid(eq_sym(f_equal fst Final))(eq_sym Dom)(eq_sym Byte)top q FinalReady). }
exact(YeBn en fin hp top r q owns key(n2w 1)ret R Q Same Away Bounds Query KeyFit P Al Hi Me Tab Key Val Ev).
Qed.
End Qb75.

Module Qb76.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb73 Qb71 Qjz QBf Qpq QrJ Qpv Qem Qb74.
Theorem Yezt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop)out:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yaj bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,Yo s hp ->Ybe s hp r ->Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,Yo s hp ->Yo t top ->Yezq hp top X Y) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc Y t dir out).
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Run Ext.
pose proof(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Plain.
pose proof(Yezl s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Sk Order Early Plain Run)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YZ q p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QgG.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(Yezm s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Accounts as(_&Base&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
refine(Yezr X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Base M AT Top _ Dom Byte KeptName Next(fun top T=>Ext hp top H T)).
intros p len a Phys Cell;destruct(Yezo X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones out key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qb76.

Module Q95.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb73 Qb71 Qjz QBf Qpq QrJ Qpv Qem Qb74 Qdj Qb75 Qb9 QYV Qa5 Qcj Qb76.
Definition YgN {F}(s t:state 64 F)(X:word 64->N->Prop)b len:=
X b len \/(88<=w2n b/\24<=len/\(forall hp,Yo s hp ->w2n hp<=w2n b) /\forall top,Yo t top ->w2n b+len<=w2n top).
Lemma Yezu {F}(s t:state 64 F)hp top X:
Yo s hp ->Yo t top ->Yezq hp top X(YgN s t X).
Proof. intros H T b len[Old|(L&W&From&End)];[now left|right;exact(conj(From hp H)(conj L(conj W(End top T))))]. Qed.

Lemma Yezv {F}(s t:state 64 F)hp top X r q:
Yo s hp ->Yo t top ->YaB t top q ->Yx q=Yx r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->(forall b len,YZ r b len ->X b len) ->
forall b len,YZ q b len ->YgN s t X b len.
Proof.
intros H T(Base&W&Wide&Live)Addr[->|Low]Cover b len Seg;[left;now apply Cover|].
pose proof(Yha _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
destruct Live as(Min' &Ak&An&Ao&E&Shape).
assert(L:exists pos,YdE t(Yx q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yau q)(table_stride q)(YcZ(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
assert(Header:b=Yx q/\len=88 \/w2n hp<=w2n b).
{ destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[left;apply Cover;left;auto|right].
split;[exact Lb|split;[exact Min|split]];intros p P;unfold Yo in H,T,P;[rewrite H in P|rewrite T in P];injection P as<-;assumption.
Qed.

Theorem Yezw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in let Y:=YgN s t X in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yaj bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,Yo s hp ->Ybe s hp r ->Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc Y t dir out) /\
forall top q,Yo t top ->Ybe t top q ->Yj t tx 40=Word(Yx q) ->forall b len,YZ q b len ->Y b len.
Proof.
intros owns key Y M Sk Order Early Xkey Cover Initial Run.
pose proof(Yezt s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y out M Sk Order Early Xkey Cover Initial Run(fun hp top=>Yezu s t hp top X))as Next.
split;[exact Next|].
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Rest).
destruct Next as(RuntimeT&h&ps&rs&zs&os&fs&index&PH&Dt&Bt&Tt&Gt&StrongT&RestT).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl s tx _ _ spec T Member)as(xs&r&ys&Eq&Slot&W&Str).
destruct(Ybl t tx _ _ spec Tt Member)as(xst&final&yst&Eqt&SlotT&Wt&Strt).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(InT:List.In final(os++fs))by(apply in_or_app;right;rewrite Eqt;apply in_elt).
assert(R:YaB s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(Rt:YaB t h final)by(apply StrongT;[exact InT|right;exists 40;split;[cbn;tauto|exact(proj2 SlotT)]]).
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Row:=YaQ s hp r R).
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,YZ r p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QgG.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
destruct(Yezm s t hp tx key r rv M H A Max Sk ltac:(lia)Fit Ts Slot Row Safe Run)as(_&_&Keep).
assert(WordFrame:Yj t tx 40=Yj s tx 40).
{ unfold Yj;apply(Keep tx 72).
- pose proof(Bounds tx 72(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))));lia.
- lia.
- lia.
- unfold YU;lia.
- intros p len Seg;exact(Apart tx 72 p len(or_intror(conj eq_refl eq_refl))Seg).
- unfold YB;rewrite Yq by lia;lia. }
assert(Adr:Yx final=Yx r)by(pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yj s tx 40=Word(Yx r))in S0;change(Yj t tx 40=Word(Yx final))in S1;congruence).
set(regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Query:forall a,Ycy key(Yau r)a ->exists b n,regular b n/\YB b n a).
{ intros a(j&J& ->);change(Yau r=52)in W;rewrite W in J;exists key,64;split;[apply QgG.active_key_region|].
unfold YB;rewrite(Yns key 52 j ltac:(lia)J).
assert(Al:aligned 3 key)by(apply aligned_align);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
assert(KeyFit:w2n key+Yau r<=dimword 64)by(change(Yau r=52)in W;rewrite W;lia).
pose proof(Yezs s t hp h tx key r final rv regular M H A Max Sk ltac:(lia)Fit Ts Slot R Rt Adr Apart
(fun b len O=>Bounds b len(or_introl(or_introl O)))Query KeyFit Safe Run)as Origin.
intros top q Qt QR QS.
assert(Id:q=final)by(apply(Ya7 t top h q final QR(YaQ t h final Rt));pose proof(proj2 SlotT)as Fd;change(Yj t tx 40=Word(Yx final))in Fd;congruence).
subst q;exact(Yezv s t hp h X r final H PH Rt Adr Origin(Cover hp r H Row(proj2 Slot))).
Qed.
End Q95.

Module Qb77.
Import Base Classical.
Import words.
Import panSem.
Import Qay6 QeH Qjz QBf Qad QaO Qaq QIP QaI Qbj Qfi Qa5 Qas Qb9.
Open Scope N_scope.

Definition Yezx {F}(s:state 64 F)(dir buf packet b:word 64)(n:N):=
88<=w2n b/\24<=n/\(forall hp,Yo s hp ->w2n b+n<=w2n hp) /\
YU b n packet 96/\(w2n b+n<=w2n dir \/w2n buf<=w2n b).




Lemma Yezy {F}(s:state 64 F)hp dir buf packet r b n:
Yo s hp ->Ybe s hp r ->w2n buf<=w2n(Yx r) ->
YZ r b n ->YU b n packet 96 ->Yezx s dir buf packet b n.
Proof.
intros H Ready Low Piece Away;pose proof(Yre s hp r b n Ready Piece)as Floor.
destruct Ready as(Base&Width&Wide&Live);pose proof(YcA s hp _ _ _ _ Live Base Wide b n Piece)as(L&Size&End).
assert(High:w2n buf<=w2n b)by lia;unfold Yezx;refine(conj L(conj Size(conj _(conj Away(or_intror High))))).
intros top P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact End.
Qed.







Lemma Yezz {F}(s:state 64 F)dir buf packet floor scratch:
112<=floor ->floor<=w2n dir ->floor<=w2n packet ->
88<=w2n scratch ->w2n scratch+52<=floor ->
88<=w2n buf ->w2n buf+64<=w2n packet ->
(forall hp,Yo s hp ->w2n packet<=w2n hp) ->
let X:=Yezx s dir buf packet in
X(n2w 88)(floor-88) /\X scratch 52/\X buf 64.
Proof.
intros Low Dir End Slo Shi Blo Bhi Fits X.
assert(Before:forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
(w2n b+n<=w2n dir \/w2n buf<=w2n b) ->X b n).
{ intros b n L Size Bound Side;refine(conj L(conj Size(conj _(conj(or_introl Bound)Side)))).
intros hp H;specialize(Fits hp H);lia. }
split;[|split];apply Before;change(w2n(n2w 88:word 64))with 88;try lia;try(left;lia);right;lia.
Qed.
End Qb77.

Module Qb78.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem.
Import Qay6 Qay4 Qay5 Qb77 QBf Qjz QeH Qdf Qem Qx5 QaO Qaq QBv QOS QCX Qpq QiH Qzz Qad QPP Qas QbQ QnQ Qae Qpv Qaxg.
Open Scope N_scope.

Definition Yf00 {F}(s:state 64 F)hp dir b n:=
exists P vals,Y0s s hp dir P vals/\YwH P b n.

Theorem Yf01 {F}(s:state 64 F)prior(X:word 64->N->Prop)buf lo slabfloor packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes:
96<=bytes ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YePI prior buf lo slabfloor s ->88<=w2n packet ->w2n slabfloor<=w2n packet ->
(forall hp,Yo s hp ->w2n packet+96<=w2n hp) ->
(forall hp,Yo s hp ->forall b n,X b n ->
88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\YU b n packet 96/\
((w2n b+n<=w2n lo \/w2n slabfloor<=w2n b) \/Yf00 s hp dir b n)) ->
YdN s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCc X s dir packet).
Proof.
intros Width(Runtime&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H1&I&J&K&L&M&N1&O&P&Q&Heat&IX).
intros(heap&acc&ks&ns&ord&half&ix&H&Al&FH&Lim&XB&GA&Base&AT&ASpan&GI&W&Ready&ISpan&Sep)Low Next Room Cover.
assert(Inv:Yfd X s s heap YYT(YePF packet)packet).
{ apply(YePH X s heap packet H Al Lim Low(Room heap H)).
intros b n Xb;destruct(Cover heap H b n Xb)as(LowB&Wide&EndB&Disj&_);auto. }
assert(Same:hp=heap)by(unfold Yo in A,H;rewrite H in A;now injection A). subst hp.
pose proof(proj1(proj2 B))as Dir.
assert(DA:dir=acc)by(rewrite GA in Dir;now injection Dir). subst dir.
split;[exact Runtime|exists heap,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]). split;[split;[exact Heat|]|exact IX].
exists s,YYT,(YePF packet);split;[exact Inv|split].
- split;[exact GA|split;[exact Base|]].
apply(Y2g _ _ _ _ _ ks ns ord half).
apply(Y8N s s heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |intros v V;exact V].
apply Y8i;intros b n Owned c k Seg;destruct(ASpan c k Seg)as(LeftBound&U).
destruct Owned as[(-> & ->)|[Xb|(rec&r& [] &_)]].
+unfold YU;lia.
+destruct(Cover heap H b n Xb)as(_&_&_&_& [[Old|New]|Physical]);try(unfold YU;lia).
destruct Physical as(P0&vals&Account&base&size&Part&LB&UB).
pose proof(YI4 s heap acc P0 vals _ c k base size Account(YVx s heap acc _ _ ks ns ord half c k AT Seg)Part)as Away;unfold YU in*;lia.
- intros c k[(-> & ->)|(p&r& [] &_)].
destruct Heat as((_&RA&ZA) &Warm).
split.
+intros ad R. specialize(RA ad R). unfold YU in*;lia.
+intros b len(ad&j&R&Z). specialize(ZA ad j b len R Z). unfold YU in*;lia.
Qed.
End Qb78.

Module Q8l.
Import Base Classical.
Import words.
Import panSem.
Import Qb78 Qb77 Qay6 QeH Qjz QBf Qdf QaI Qbj QaQ QaR QbQ QaW Qbb Qbt Qb9 Qad QaO Qaq Qfi Qa5 Qas QaH Qec QY QU Qae Qzz QnQ QCX.
Open Scope N_scope.

Definition YY2 {F}(s:state 64 F)dir buf packet b len:=
Yezx s dir buf packet b len \/
(88<=w2n b/\24<=len/\YU b len packet 96/\
forall hp,Yo s hp ->w2n b+len<=w2n hp/\Yf00 s hp dir b len).

Lemma Yf02 {F}(s:state 64 F)prior buf dir packet bs pl rows count bo arr tx log cell floor msg fence first owns bytes:
96<=bytes ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YePI prior buf dir buf s ->88<=w2n packet ->w2n buf<=w2n packet ->(forall hp,Yo s hp ->w2n packet+96<=w2n hp) ->
YdN s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns
(YCc(YY2 s dir buf packet)s dir packet).
Proof.
intros W T S L G Fit;apply(Yf01 s prior _ buf dir buf packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes W T S L G Fit).
intros hp H b n[(Base&Size&End&Apart&Slab)|(Base&Size&Apart&Ready)].
- exact(conj Base(conj Size(conj(End hp H)(conj Apart(or_introl Slab))))).
- destruct(Ready hp H)as(End&P);exact(conj Base(conj Size(conj End(conj Apart(or_intror P))))).
Qed.

Import finite_map.
Import Qbd Qbs QbR Qcj.
Theorem Yf03 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec(block:bool):
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->List.In spec(if block then block_rows++[YaF]else tx_rows) ->
Yo s hp ->Ybe s hp row ->Yj s(if block then bs else tx)(record_offset spec)=Word(Yx row) ->
forall b len,YZ row b len ->YY2 s dir buf packet b len.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ix&H&Directory&B&T&Group&Strong&Sep&Rest)P Width Member Hp Ready Field b len Piece.
assert(Find:exists q,List.In q(old++fresh) /\Yj s(if block then bs else tx)(record_offset spec)=Word(Yx q)).
{ destruct block;cbn in Member|- *;[destruct(Ybl s bs _ _ spec B Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybl s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q&InQ&Fd).
assert(Q:row=q)by(apply(Ya7 s hp h row q Ready(proj1(proj1 Group q InQ)));congruence).
subst q;destruct(Sep row InQ b len Piece)as(Cover&_).
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
assert(Find:exists q,List.In q(old0++fresh0) /\Yj s(if block then bs else tx)(record_offset spec)=Word(Yx q)).
{ destruct block;cbn in Member|- *;[destruct(Ybl s bs _ _ spec Bl Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(Ybl s tx _ _ spec Tr Member)as(xs&q&ys&Eq&Slot&W&Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q&I0&Field0);assert(I:List.In q((old0++fresh0)++warm))by(apply in_or_app;now left).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(Q:row=q)by(apply(Ya7 s hp heap row q Ready Rq);congruence).
subst q;specialize(Aq packet bytes b len P Piece).
destruct Ready as(Base&Width0&Wide&Live);destruct(YcA s hp _ _ _ _ Live Base Wide b len Piece)as(L&Size&End).
right;refine(conj L(conj Size(conj _ _)));[unfold YU in*;lia|].
intros top At;unfold Yo in At,H,Hp;rewrite Hp in At,H;injection At as<-;injection H as<-.
split;[exact End|]. destruct Directory as(_&_&_&_&Index&_).
exists parts,(Ye5N s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.

Theorem Yf04 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->List.In spec tx_rows ->
Yo s hp ->Ybe s hp row ->Yj s tx(record_offset spec)=Word(Yx row) ->
forall b len,YZ row b len ->YY2 s dir buf packet b len.
Proof. exact(Yf03 s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec false). Qed.

Theorem Yf05 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
96<=bytes ->Yo s hp ->Ybe s hp row ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx row)) ->
forall b len,YZ row b len ->YY2 s dir buf packet b len.
Proof.
intros(_&h&parts&records&zones&old&fresh&ix&H&Directory&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX)Wide Hp R Field b len Piece.
pose proof(YaQ s h ix Ready)as Ri.
assert(E:row=ix)by(apply(Ya7 s hp h row ix R Ri);rewrite Field in Name;now injection Name).
subst ix;destruct(SI b len Piece)as(Cover&_);pose proof(IX b len Piece)as Away.
destruct R as(Base&W&Stride&Live);destruct(YcA s hp _ _ _ _ Live Base Stride b len Piece)as(L&Size&End).
right;refine(conj L(conj Size(conj _ _)));[unfold YU in*;lia|].
intros top At;unfold Yo in At,H,Hp;rewrite Hp in At,H;injection At as<-;injection H as<-.
split;[exact End|]. destruct Directory as(_&_&_&_&Index&_).
exists parts,(Ye5N s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.
End Q8l.

Module Qb79.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QCE QaW Qbb QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH Qjz QBf Qb6i Qb6w QaQ Qbt Qbj QaR Qayt QlS Qfi Qoh Qb6x Qaz.
Definition Yf06 {F}(s:state 64 F)bs tx(X:word 64->N->Prop):=
X(YE bs)52/\forall hp r,Yo s hp ->Ybe s hp r ->
Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len.

Lemma Yf07 {F}(s t:state 64 F)bs tx X:
Yl t=Yl s ->Yf06 s bs tx X ->Yf06 t bs tx X.
Proof.
intros Frame[K Old];split;[exact K|];intros hp r H R S.
apply(Old hp r);[change(Yo(Yl t)hp)in H;rewrite Frame in H;exact H|
destruct R as(B&W&Wide&Content);refine(conj B(conj W(conj Wide _)));apply(Yly t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl(f_equal(@memaddrs 64 F)(eq_sym Frame)) (f_equal(@be 64 F)(eq_sym Frame)));intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))|
change(Yj(Yl t)tx 40=Word(Yx r))in S;rewrite Frame in S;exact S].
Qed.
Theorem Yf08 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
Yf06 u bs tx X ->Yf06 z bs tx X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained(K&Cover).
split;[exact K|]. intros top q Pt Q SlotT b0 len Piece.
pose proof Tables as(_&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl u tx _ _ spec T Member)as(xs&row&ys&Eq&Bind&W&Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G row InR))as R.
pose proof(proj2 Bind)as Slot;change(Yj u tx 40=Word(Yx row))in Slot.
pose proof(Yezj start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained spec Member hp row H R Slot top q Pt Q SlotT)as E.
subst q;exact(Cover hp row H R Slot b0 len Piece).
Qed.
Import Q95 Qb76 Q8l QgG QbG Qa8.



Lemma Yf09 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->Yf06 s bs tx X ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X s dir out) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
let Y:=YgN s t X in YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc Y t dir out) /\Yf06 t bs tx Y.
Proof.
intros owns M Sk Order Early[K Old]Init Run Y.
destruct(Yezw s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out M Sk Order Early K Old Init Run)as(Final&Covers).
exact(conj Final(conj(or_introl K)Covers)).
Qed.
End Qb79.

Module Qb7A.
Import Base Classical.
Import words.
Import panSem.
Import QaA Qbd Qbs QaW Qbb QaI Qn6.
Lemma Yf0A {F}(s:state 64 F)h hp bs tx msg old fresh warm os fs ws owns:
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->List.Forall2(YaR s msg)message_access_rows ws ->
YcY s h owns((os++fs)++ws) ->
old=os/\fresh=fs/\warm=ws.
Proof.
intros B T W Final B1 T1 W1 G;split;[|split].
- apply(Yhp s hp h bs _ _ _ B B1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yhp s hp h tx _ _ _ T T1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(Yhp s hp h msg _ _ _ W W1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto.
Qed.
End Qb7A.

Module Qb7B.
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
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")YNa)(functions guestAst)=true/\keeps_key(strlit "bs")YNa allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")YNa)(functions guestAst)=true/\keeps_key(strlit "ts")YNa allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7A.
Theorem Yf0B {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp old fresh warm,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) /\
Y7 t bs tx msg fence first owns/\(forall a,YB msg 176 a ->memory t a=memory s a) /\
forall hp warm,Yo s hp ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe s hp r) ->forall r b k a,List.In r warm ->YZ r b k ->YB b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Disjoint Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yo in Ph;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ph;injection Ph as<-.
destruct(Yzg s bs tx msg fence first hp owns Rt H)as(os0&fs0&ws0&Block&TxRows&Warm&Gr&Recover).
assert(O:old=os0).
{ apply(Yhp s hp hp bs _ _ _ Bl Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(T:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ Tr TxRows);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
set(rows0:=(old++fresh)++ws0).
set(pinned:=fun(b:word 64)(k:N)=>(b=bs/\k=80)\/(b=tx/\k=72)\/(b=msg/\k=176)\/exists r,List.In r rows0/\YZ r b k).
assert(Range:forall b k,Yum pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]|(-> & ->)];try(unfold sourceBase in Low;lia).
destruct(proj1(proj1 Gr r I))as(L&W&Wide&Live);exact(YcA s hp _ _ _ _ Live L Wide b k S). }
assert(Away:Yav(Yum pinned buf)index).
{ intros b k q m[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]|Buf]Seg.
- pose proof(Apart(n2w 88)(w2n bs+80-88)q m(or_introl(conj eq_refl eq_refl))Seg)as A.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in A;unfold sourceBase in Low;lia.
- apply(Apart _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
- destruct(proj1(Disjoint hp index H Name Ready q m Seg));[right|left];assumption.
- apply in_app_or in I as[I|I].
+apply(Apart _ _ _ _(or_intror(or_intror(ex_intro _ r(conj I S))))Seg).
+destruct(proj2(Disjoint hp index H Name Ready q m Seg)ws0 r b k Warm I(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))S);[right|left];assumption.
- exact(Scratch b k q m Buf Seg). }
destruct(YeDf initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
destruct allocation_record_names as[(G1&B1)(G2&B2)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Keep:forall a,Yh9 bs tx msg rows0 a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(r&b&k&I&S&Cell)]]].
- apply(Words bs 80 a(or_introl(conj eq_refl eq_refl))B);unfold YB in B;left;lia.
- apply(Words tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))T);unfold YB in T;right;lia.
- apply(Words msg 176 a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Msg);unfold YB in Msg;right;lia.
- apply(Words b k a(or_intror(or_intror(or_intror(ex_intro _ r(conj I S)))))Cell).
destruct(proj2(proj1 Gr r I)buf 64 b k Buf S);unfold YB in Cell;[right|left];lia. }
split.
{ intros h xs ys zs H0 BX TY WZ G0.
destruct(Yf0A s h hp bs tx msg old fresh ws0 xs ys zs owns Bl Tr Warm Gr BX TY WZ G0)as(<- & <- & <-);exact Keep. }
split;[exact(Recover t top Ptr A Span(Yap _ _ G1(allocation,s)C B1 _ _ Run) (Yap _ _ G2(allocation,s)C B2 _ _ Run)Dom Byte Keep)|].
split;[intros a W;apply Keep;right;right;left;exact W|].
intros h rs _ Rw Rready r b k a Member Seg Cell.
assert(E:rs=ws0)by(apply(Yhp s h hp msg _ _ _ Rw Warm Rready);intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
subst rs;apply Keep;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact Member|auto].
Qed.
End Qb7B.

Module Qb7C.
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
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")YNa)(functions guestAst)=true/\keeps_key(strlit "bs")YNa allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")YNa)(functions guestAst)=true/\keeps_key(strlit "ts")YNa allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7B.
Theorem Yf0C {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
Y7 t bs tx msg fence first owns/\(forall a,YB msg 176 a ->memory t a=memory s a) /\
forall hp warm,Yo s hp ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe s hp r) ->forall r b k a,List.In r warm ->YZ r b k ->YB b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run.
exact(proj2(Yf0B initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)).
Qed.
End Qb7C.

Module Qb7D.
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
Import Qass Qdf Qje Qty Qh5 Qau9 Qb7C QYV QkI QdV QPU QlS QA2 Qhv Qfi Qem QiC Qaty.
Theorem Yf0D {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
Tables s ->Yby s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint Run.
destruct(Yf0C initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=Yeo s hp dir parts records zones).
set(pinned:=fun b k=>YL8 bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,Yum pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcA s hp _ _ _ _ Live L Wide b k S).
- exact(Ync s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yav(Yum pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YBW s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeDf initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=Yv2 parts hp top).
assert(Shape:more=parts \/(more=Ypf parts hp top/\w2n hp+24<=w2n top))
by(unfold more,Yv2;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,Ycw parts records zones b k ->Ycw more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcM t top dir more records zones).
{ refine(Ypj s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape
(Yap _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YBW s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YB in Cell;lia. }
assert(OwnBuf:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YB in Cell;[right|left];lia. }
assert(Fb:forall a,YB bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YB in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YB tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YB in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybe s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YAC t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(Yeb3 s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
split;[exact Final|exists top,more,records,zones,old,fresh,(YdA index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(YkD s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaB s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Ft;unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(YYD s t hp top dir parts records zones index(YdA index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qb7D.

Module Qb7E.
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
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qbj Qbt Qau9 Qxb QG Q1x QZ Qac Qab.
Theorem Yf0E {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhF false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(YhF false,s)=(Some(panSem.Return rv),t) ->
Yoa s t tx/\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128/\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YL8 bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yx index)+88<=w2n hp)by(exact(proj2(Yda s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,Yum pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(YcA s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yav(Yum pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Yda s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeDf initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top&arrays&_&_&_&_&_&_&Words).
split.
- split.
+unfold Yj;apply(Words tx 72);[left;right;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+intros aw Slot off In;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybl s tx _ _ spec Tr ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &W&Str).
change(Yj s tx 16=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:YZ q(Yx q)88)by(left;auto).
assert(Pin:pinned(Yx q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
unfold Yj;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
*unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q)_ _ _ _ Own Seg);[right|left];lia.
- intros a Lo[End|(End&Outside)].
+apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+apply(Words(n2w 88)prefix);[right;auto|unfold YB,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qb7E.

Module Qb7F.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QiH Qpv QrJ Qpq QPP QW2 Qkj Qaxj Qad Qio Qfj Qae Qaq QaO Qas QyQ Qx5 QBf QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qb6l Qay3 QdV Qje Qdf QaI QQ Qb6i QeH Qjz Qb71 QOS Qcp Qem QCX Qb72 Qd7.
Lemma Yf0F {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out low length:
Yfd X origin s hp rows R out ->accounts_at s hp dir(YuZ rows R X)(YFM rows)ks ns ord half ->
YcM s hp dir parts records zones ->Yv1 dir records zones low ->
X(n2w 88)length ->low<=88+length ->
forall b len,Yezn s hp dir rows R ks ns ord half parts records zones b len ->low<=w2n b.
Proof.
intros Group AT Dir Floor Old End b len Phys.
destruct(Yezo X origin s hp dir rows R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L&Size&_).
assert(Use:YU(n2w 88)length b len ->low<=w2n b)by(change(88+length<=w2n b \/w2n b+len<=88 ->low<=w2n b);lia).
destruct Phys as[[Reg|Table]|Piece].
- apply Use;destruct(proj1(proj2(proj1 Group))_ _ Old)as(_&_&_&Lists&Rows).
destruct Reg as[V|[[]|(ad&r&Member& [T|(-> & ->)])]];[exact(Lists b len V)|exact(proj1(Rows ad r Member)b len T)|exact(proj2(Rows ad r Member))].
- pose proof(YI4 s hp dir _ _ _ b len _ _(Y2g _ _ _ _ _ ks ns ord half AT)
(YVx s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Old)))as Disj.
apply Use;unfold YU in*;tauto.
- exact(YuU s hp dir parts records zones low(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
Qed.
End Qb7F.

Module Qb7G.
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
Import Qb6y Qau3 QqK Qeb QwF Q30 Qau5 QgG QJc.
Import Q65 Qbs Qcl ProtectedGlobal Qdd.
Theorem Yf0G {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in
YBB p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\
Yoa s t tx/\forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Proof.
intros base owns Piece M K Low Hi Inv Run.
destruct(YLk s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
split;[exact(YebA s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv(or_introl(conj eq_refl eq_refl))Low Hi Own G D Byte Words)|].
exact(conj(YeoW s t bs tx msg fence first owns buf 64(proj1 Inv)Own ltac:(lia)Hi Words)Words).
Qed.
End Qb7G.

Module Qb7H.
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
Import Qb7G Q65 ProtectedGlobal Qb3K.
Theorem Yf0H {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBB p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->evaluate(p,s)=(None,t) ->Yby t msg.
Proof.
intros owns Piece M K Low Hi Inv Stable Run.
destruct(proj1 Inv)as(hp&os&fs&ws&H&_).
destruct(YLk s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yeq5 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp 0 Inv Stable H(N.le_refl _)ltac:(lia)ltac:(lia)Low Hi _ D Byte _).
- refine(ProtectedGlobal.globals_check_sound(Yag false)_(YvW _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
- intros a _ _;exact(Words a).
Qed.
End Qb7H.

Module QXz.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb71 Qpq QrJ Qpv Qem.

Import Q95 Qau9 Qb7D Qb7E Qxb QfH Qes Qass QaO Qb7F Qzz Qar QZ Qcj Qdf Qb73 Qx5 QbR Qb74 Qjz QBf.
Local Abbreviation allocation:=(YhF false).
Import Qb7G Q65 Qb7H Q30 ProtectedGlobal QaA Qbj Qb9 Qbd Qbs Qbt QaQ.
Definition YBq {F}(s:state 64 F)bs(X:word 64->N->Prop):=
forall hp r,Yo s hp ->YaB s hp r ->
(Yj s bs 72=Word(Yx r) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r))) ->
forall b len,YZ r b len ->X b len.
Lemma Yf0I {F}(s t:state 64 F)bs X:
Yl t=Yl s ->YBq s bs X ->YBq t bs X.
Proof.
intros E Old hp r H R S;apply(Old hp r);[change(Yo(Yl t)hp)in H;now rewrite E in H|change(YaB(Yl t)hp r)in R;now rewrite E in R|].
destruct S as[B|I];[left;change(Yj(Yl t)bs 72=Word(Yx r))in B;now rewrite E in B|right;change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx r)))in I;now rewrite E in I].
Qed.
Theorem Yf0J {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop)out:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBB p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->YBq s bs X ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X s dir out) ->
evaluate(p,s)=(None,t) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X t dir out) /\YBq t bs X.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Run.
pose proof(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yf0G s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
split.
- refine(Yezp X origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ hp(conj Stop(conj Al(conj(N.le_refl _)Max))))_ Dom Byte(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)Final).
intros b len a Phys Cell0;apply Words;pose proof(Y4c X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len Phys)as Away;unfold YB,YU in*;lia.
- assert(Own:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaB s hp r ->(forall b len,YZ r b len ->YU buf 64 b len) ->YBH t(Yx r)=YBH s(Yx r)).
{ intros r Rdy A;assert(S:YZ r(Yx r)88)by(left;auto).
pose proof(Yda s hp r _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx r)off=Yj s(Yx r)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YU in A;lia. }
unfold YBH,YNP;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,YaB s hp q/\Yx q=Yx r/\(Yj s bs 72=Word(Yx q) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx q))) /\(forall b len,YZ q b len ->YU buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yx q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ(or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q&Q&Id&Old&Away).
assert(E:r=q)by(rewrite<-(YqK t h r(YaQ t h r Rt)),<-Id,(Same q Q Away);exact(YqK s hp q(YaQ s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End QXz.

Module QSj.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb71 Qpq QrJ Qpv Qem.

Import Q95 Qau9 Qb7D Qb7E Qxb QfH Qes Qass QaO Qb7F Qzz Qar QZ Qcj Qdf Qb73 Qx5 QbR Qb74 Qjz QBf.
Local Abbreviation allocation:=(YhF false).
Import Qb7G Q65 Qb7H Q30 ProtectedGlobal QaA Qbj Qbd Qbs Qbt QaQ.
Import QXz Qb9 Qcj.
Definition YRa {F}(s t:state 64 F) (p:word 64):=
forall a,YB p 88 a ->memory t a=memory s a.
Theorem Yf0K {F}(s t:state 64 F)hp bs block ix(X:word 64->N->Prop):
Yo s hp ->YaB s hp block ->YaB s hp ix ->
Yj s bs 72=Word(Yx block) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
Yj t bs 72=Yj s bs 72 ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
YRa s t(Yx block) ->YRa s t(Yx ix) ->
YBq s bs X ->YBq t bs X.
Proof.
intros Hp B I Field Name Cell NameEq HB HI Cover.
assert(Same:forall h r q,YaB t h r ->YaB s hp q ->Yx r=Yx q ->YRa s t(Yx q) ->r=q).
{ intros h r q R Q Eq Keep;assert(End:w2n(Yx q)+88<=w2n hp)by(exact(proj2(Yda s hp q _ _ Q(or_introl(conj eq_refl eq_refl))))).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx q)off=Yj s(Yx q)off).
{ intros off O;unfold Yj;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YBH t(Yx q)=YBH s(Yx q))by(unfold YBH,YNP;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite<-(YqK t h r(YaQ t h r R)),Eq,D;exact(YqK s hp q(YaQ s hp q Q)). }
intros h r P R[FieldT|NameT].
- assert(E:r=block)by(apply(Same h r block R B);[congruence|exact HB]).
subst r;exact(Cover hp block Hp B(or_introl Field)).
- assert(E:r=ix)by(apply(Same h r ix R I);[rewrite NameEq,Name in NameT;now injection NameT|exact HI]).
subst r;exact(Cover hp ix Hp I(or_intror Name)).
Qed.
End QSj.

Module Qb7I.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QCE QaW Qbb QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH Qjz QBf Qb6i Qb6w QaQ Qbt Qbj QaR Qayt QSj QXz Qes.
Import ListNotations.
Theorem Yf0L {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
forall X,YBq u bs X ->YBq z bs X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(Yeb7 u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
intros X Cover.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl u bs _ _ YaF B Member)as(xs&q&ys&Eq&Bind&W&Str).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst YsO));apply in_map_iff;exists(f,cmd);auto. }
assert(Closed:keeps_key(Yag false)YeEZ cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Scan At))))as Code.
eapply(Yf0K u z hp bs q ix X);[exact H|exact(Strong q InQ(or_introl Old))|exact Ready|exact(proj2 Bind)|exact Name| |exact(Yap _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)| | |exact Cover].
- unfold Yj;apply(Keep bs 80);[exact(proj1 Regions)|unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- intros a InA;apply(Keep _ 88 a(Sep q InQ _ _(or_introl(conj eq_refl eq_refl)))InA).
- intros a InA;apply(Keep _ 88 a(SI _ _(or_introl(conj eq_refl eq_refl)))InA).
Qed.
End Qb7I.

Module QV4.
Import QaA Qn6.
Import Base Classical.
Import words.
Import panSem.
Import Qb78 Qb77 Qay6 QeH Qjz QBf Qdf QaI Qbj QaQ QaR QbQ QaW Qbb Qbt Qb9 Qad QaO Qaq Qfi Qa5 Qas QaH Qec QY QU Qae Qzz QnQ QCX.
Open Scope N_scope.

Import Q8l Qty Qez QkI Qem Qcj Qbs QGO Qd5 QRc Qdc QcF Qbd Qd2 Qak QSj QZ QbA.
Lemma Yf0M {F}(s t:state 64 F)base specs xs ys:
List.Forall2(YaR s base)specs xs ->List.Forall2(YaR t base)specs ys ->
(forall spec,List.In spec specs ->Yj t base(record_offset spec)=Yj s base(record_offset spec)) ->
forall q,List.In q ys ->exists r,List.In r xs/\Yx q=Yx r.
Proof.
intros B;revert ys;induction B as[|spec r rest rs Bound Tail IH];intros ys T Words q J;inversion T;subst;[contradiction|].
lazymatch goal with Other:YaR t base spec ?peer|-_=>destruct J as[<-|J];[exists r;split;[now left|pose proof(proj2(proj1 Bound))as E;pose proof(proj2(proj1 Other))as E2;change(Yj t base(record_offset spec)=Word(Yx peer))in E2;rewrite Words in E2 by(now left);congruence]|]end.
destruct(IH _ ltac:(eassumption) (fun sp InS=>Words sp(or_intror InS))q J)as(item&I&E);exists item;auto using in_cons.
Qed.
Lemma YFJ {F}(s t:state 64 F)hp top r q:
Ybe s hp r ->Ybe t top q ->Yx q=Yx r ->
YRa s t(Yx r) ->q=r.
Proof.
intros R Q Eq Keep;pose proof R as(Base&Width&Stride&Live).
destruct(YcA s hp _ _ _ _ Live Base Stride _ _(or_introl(conj eq_refl eq_refl)))as(_&_&End).
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx r)off=Yj s(Yx r)off).
{ intros off O;unfold Yj;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YBH t(Yx r)=YBH s(Yx r))by(unfold YBH,YNP;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite<-(YqK t top q Q),Eq,D;exact(YqK s hp r R).
Qed.
Theorem Yf0N {F}(s t:state 64 F)bs tx msg owns hp old fresh warm(X Y:word 64->N->Prop):
Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->Yjr s bs tx msg owns X ->
(forall b len,X b len ->Y b len) ->
(forall spec,List.In spec(block_rows++[YaF]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
(forall r q top,List.In r((old++fresh)++warm) ->Yo t top ->Ybe t top q ->Yx q=Yx r ->
q=r \/(forall b len,YZ q b len ->Y b len)) ->Yjr t bs tx msg owns Y.
Proof.
intros Hp B T W G Cover Ext Bs Ts Msg Class top os fs ws H B1 T1 W1 G1 a At.
assert(Older:Yh9 bs tx msg((old++fresh)++warm)a ->exists b len,Y b len/\YB b len a).
{ intros A;destruct(Cover hp old fresh warm Hp B T W G a A)as(b&len&Xb&C);exists b,len;auto. }
destruct At as[C|[C|[C|(q&b&len&I&Seg&Cell)]]];[apply Older;now left|apply Older;right;now left|apply Older;right;right;now left|].
assert(Origin:exists r,List.In r((old++fresh)++warm) /\Yx q=Yx r).
{ apply in_app_or in I as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(Yf0M s t bs _ _ _ B B1 Bs q J)as(r&K&E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yf0M s t tx _ _ _ T T1 Ts q J)as(r&K&E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yf0M s t msg _ _ _ W W1 Msg q J)as(r&K&E);exists r;split;[apply in_or_app;auto|exact E]. }
destruct Origin as(r&J&Eq);destruct(Class r q top J H(proj1(proj1 G1 q I))Eq)as[->|New].
- apply Older;right;right;right;exists r,b,len;auto.
- exists b,len;auto.
Qed.
End QV4.

Module Qb7J.
Import QcF.
Import panLang.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb71 Qpq QrJ Qpv Qem.

Import Q95 Qau9 Qb7D Qb7E Qxb QfH Qes Qass QaO Qb7F Qzz Qar QZ Qcj Qdf Qb73 Qx5 QbR Qb74 Qjz QBf.
Local Abbreviation allocation:=(YhF false).
Import Qb7G Q65 Qb7H Q30 ProtectedGlobal QaA Qbj Qbd Qbs Qbt QaQ.
Import QXz Qb9 Qcj QSj QjD QV4 QGO Qb79 Qd5 Qno QYf.
Lemma YRX {F}(s t:state 64 F)bs tx msg owns X:
Yl t=Yl s ->Yjr s bs tx msg owns X ->Yjr t bs tx msg owns X.
Proof.
intros E Cov hp old fresh warm H B T W G.
apply(Cov hp old fresh warm).
- change(Yo(Yl s)hp);rewrite<-E;exact H.
- change(List.Forall2(YaR(Yl s)bs)(block_rows++[YaF])old);rewrite<-E;exact B.
- change(List.Forall2(YaR(Yl s)tx)tx_rows fresh);rewrite<-E;exact T.
- change(List.Forall2(YaR(Yl s)msg)message_access_rows warm);rewrite<-E;exact W.
- eapply YkD;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)(eq_sym E))|exact(f_equal(@be 64 F)(eq_sym E))|].
intros;exact(f_equal(fun z=>memory z _)(eq_sym E)).
Qed.
Lemma Yf0O {F}(s:state 64 F)bs tx msg owns(X Y:word 64->N->Prop):
(forall b len,X b len ->Y b len) ->Yjr s bs tx msg owns X ->Yjr s bs tx msg owns Y.
Proof. intros Ext C hp os fs ws H B T W G a A;destruct(C hp os fs ws H B T W G a A)as(b&len&Xb&V);exists b,len;auto. Qed.
Theorem Yf0P {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->Y7 s bs tx msg fence first owns ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yjr s bs tx msg owns X ->(forall b len,X b len ->Y b len) ->(forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->forall b len,YZ r b len ->Y b len) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->Yjr t bs tx msg owns Y.
Proof.
intros owns M(hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&B&T&W&Gr&ND&Bounds)
(_&h0&parts&records&zones&os&fs&ix&Ptr&Dir&Bt&Tt&Gt&Strong&Rest)Cov Ext Mark Run.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&r&ys&Eq&Slot&Wd&Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R&Apart).
destruct(YoQ s t bs(Yx r)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&Tab&Key&Val&Body).
assert(Ge:YcY en hp owns((old++fresh)++warm)).
{ eapply YkD;[exact Gr|reflexivity|exact(f_equal(@memaddrs 64 F)Entry)|exact(f_equal(@be 64 F)Entry)|];intros;exact(f_equal(fun z=>memory z _)Entry). }
pose proof(proj1(proj1 Ge r InR))as Re.
assert(He:Yo en hp)by(change(Yo(Yl en)hp);now rewrite Entry).
assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Entry).
assert(Keep:forall p size a,88<=w2n p ->24<=size ->w2n p+size<=w2n hp ->
(forall c k,YZ r c k ->YU p size c k) ->YB p size a ->memory t a=memory s a).
{ intros p size a Low Wide End Sep Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(Ykj en fin hp r key(n2w 1)ret Re He Max Me Tab Key Val Body p size a Low Wide End);[|exact Cell].
apply(proj1(Yfg(fun c k=>c=p/\k=size)r));[intros c k x len[-> ->]In;exact(Sep x len In)|auto]. }
assert(Record:forall p size a,owns p size ->YB p size a ->memory t a=memory s a).
{ intros p size a O C;destruct(Bounds p size O)as(L&K&End);exact(Keep p size a L K End(fun c k S=>Apart p size c k O S)C). }
assert(BsWord:forall off,off+8<=80 ->Yj t bs off=Yj s bs off).
{ intros off Off;unfold Yj;apply(Record bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Yf0N s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply BsWord;apply in_app_or in J as[J|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;assert(Off:record_offset sp+8<=72)by(unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity).
unfold Yj;apply(Record tx 72);[left;left;right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
unfold Yj;apply(Record fence(w2n first-w2n fence));[left;right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(Yx p=Yx r))as[Same|Different].
+right;destruct(Ybl t bs _ _ YaF Bt Member)as(us&row&vs&Er&SlotT&_).
assert(Old:List.In row os)by(rewrite Er;apply in_elt).
assert(Rt:YaB t h0 row)by(apply Strong;[apply in_or_app;auto|auto]).
pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(Yj s bs 72=Word(Yx r))in S0;change(Yj t bs 72=Word(Yx row))in S1.
assert(EqR:q=row)by(apply(Ya7 t top h0 q row Q(YaQ t h0 row Rt));rewrite BsWord in S1 by lia;congruence).
subst q;exact(Mark h0 row Ptr Rt S1).
+left;apply(YFJ s t hp top p q(proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:YZ p(Yx p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base&Width&Stride&Live).
destruct(YcA s hp _ _ _ _ Live Base Stride _ _ Header)as(L&Size&End).
apply(Keep(Yx p)88);try assumption.
intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence)_ _ c k Header S).
Qed.
End Qb7J.

Module Qb7K.
Import Qn6.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QCE QaW Qbb QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH Qjz QBf Qb6i Qb6w QaQ Qbt Qbj QaR Qayt Qb59 QGO Qayu Qd5.
Import ListNotations.
Theorem Yf0Q {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
forall X,Yjr u bs tx msg owns X ->Yjr z bs tx msg owns X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit0&Rest).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(Yeb7 u tx hp old fresh _ parts records zones T G Sep Key))as(stop&more&rs&zs&Grow&Step&End&Keep).
intros X Cover;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yevh u z bs tx msg fence first hp stop owns X Runtime H(proj1 Grow)Dom Byte Cover).
intros os fs ws Block Tr Warm Gr.
assert(Part:forall r,List.In r(os++fs) ->Ybe u hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(Yhp u hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(Yhp u hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;intros a[C|[C|[C|(r&base&len&I&Seg&C)]]].
- exact(Keep bs 80 a(proj1 Regions)C).
- exact(Keep tx 72 a(proj1(proj2 Regions))C).
- exact(Keep msg 176 a(proj1(proj2 Heat))C).
- apply(Keep base len a);[|exact C]. apply in_app_or in I as[Early|Hot];[exact(Sep r Early base len Seg)|].
exact(Yeb3 u hp parts records zones msg(proj2 Heat)ws Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot base len Seg).
Qed.
End Qb7K.

Module Qvo.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K.
Definition Ydm {F}(s:state 64 F)(bs tx buf arr msg:word 64)owns X:=
Yf06 s bs tx X/\ X buf 64/\ X(n2w 88)(w2n arr+128-88) /\ YBq s bs X/\ Yjr s bs tx msg owns X.
Lemma Yzm {F}(s t:state 64 F)bs tx buf arr msg owns X:
Yl t=Yl s ->Ydm s bs tx buf arr msg owns X ->Ydm t bs tx buf arr msg owns X.
Proof. intros E(Mk&Buf&P&C&Look);exact(conj(Yf07 s t bs tx X E Mk)(conj Buf(conj P(conj(Yf0I s t bs X E C)(YRX s t bs tx msg owns X E Look))))). Qed.
End Qvo.

Module Qb7L.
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
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU.
Theorem Yf0R {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(Yrx s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(YerC en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(YZQ en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(Yeoc en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words).
split;[exact(Yrx fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End Qb7L.

Module Qb7M.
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
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Theorem Yf0S {F} root(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->reached root start block_lookup_tail s ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
(forall u v r,reached root start after_block_read u ->Tables u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->Tables v) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Tables t.
Proof.
intros owns Tables M At Init Arg Slot Row Witness Run.
assert(Transfer:forall u v:state 64 F,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Yph root start s t addr ret At(proj1 M)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Transfer s t Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Se:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(Ie:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yf0R en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me(Transfer s en Entry Init)In Se Ie Exec)as(Tf&_).
exact(Transfer last t Exit(Witness before last ret Visit(Transfer fin before Next Tf)RunW)).
Qed.
End Qb7M.

Module Qb7N.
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
Import Qb35 Qb34 QlS Qb3I Qb3h QRS Qoh.
Theorem Yf0T {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->List.In spec(block_rows++[YaF]) ->Yj s bs(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yby t msg.
Proof.
intros owns(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
destruct(Ybl s bs _ _ spec Bl Member)as(xs&q&ys&Eq& (_&Field) &Fmt&Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Qr:Ybe s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(Ykj s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeq3 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YBU s t ret M Run(Yag false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L&Size&End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:old=os)by(apply(Yhp s hp hp bs _ _ _ Bl Br);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]).
apply in_or_app;left;apply in_or_app;left;rewrite<-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(Yfg owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YB in*;lia.
- intros b k a Seg Cell;destruct Ready as(L&W&Wide&Live).
destruct(Yha s hp _ _ _ _ Live L Wide b k Seg)as(Lb&Min&End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(Yfg(YZ index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(Yer9 s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End Qb7N.

Module Qb7O.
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
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7N QfH Qb66.
Theorem Yf0U {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yby t msg.
Proof.
intros owns M Inv Stable Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(Yrx s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
apply(YnK fin t msg Exit).
exact(Yf0T en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF _ addr(n2w 1)rv Ie(YnK s en msg Entry Stable)Member D Me T K V Body).
Qed.
End Qb7O.

Module Qb7P.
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
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty QfH Qb3K Q1x Qbj Qb9 QaQ QU QY QZ QbQ Qbt.
Theorem Yf0V input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yoa en last tx/\forall b len a,owns b len ->YB b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
split.
- split.
+unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros aw Slot off InOff;set(peer:=Build_record_table 16 20 24 32).
destruct(Ybl en tx _ _ peer Tr ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &W&Stride).
change(Yj en tx 16=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V&Wd&Wide&Live) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;auto).
destruct(YcA en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B[L0 E]Lo;destruct(Bounds b len B)as(_&_&End);apply Old;lia.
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
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb68 Q1x.
Theorem Yf0W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yoa s t tx/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(Yrx s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
destruct(Yeyf en fin bs pl rows n bo arr tx log buf msg fence first packet stop YaF _ addr(n2w 1)rv Member D T K V Me(proj1 Ie)Body)as((Aw&Fields) &Kept).
split.
- split.
+change(Yj(Yl t)tx 16=Yj(Yl s)tx 16);rewrite Exit,<-Entry;exact Aw.
+intros aw AwSlot off I;change(Yj(Yl t)aw off=Yj(Yl s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(Yj(Yl en)tx 16=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End Qb7Q.

Module Qb7R.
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
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qb3N Qb72 Qjz QBf Qpq Qdf Qb7F Qd7 Qb73 Qb71 Qpv QrJ.
Theorem Yf0X input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)out prefix:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X en dir out) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdN last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X last dir out).
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Run Time.
pose proof(Yei en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YeqO input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJO en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yho after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
refine(Yezp X origin en last hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Me AT(ex_intro _ next(conj Hn(conj Align Grow)))_ Dom Byte Gl Final).
assert(Lower:Yv1 dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
intros b len a Phys Cell0;pose proof(Yf0F X origin en hp dir registry R ks ns ord half parts records zones out lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yezo X origin en hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(_&_&End).
apply(YjQ en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max ltac:(unfold YB in Cell0;lia)Nib);unfold lo,YB in*;try assumption;lia.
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
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QCS Q42 Qb2 QdA.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key YeI0)(functions guestAst) &&
keeps_key key YeI0 setter)[strlit "bs";strlit "ts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Q95.
Theorem Yf0Y {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
Y7 s bs tx msg fence first owns ->Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhY s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp top r q,Yo s hp/\Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\YaB s hp r/\YaB t top q/\Yx r=dst/\Yx q=dst/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\
forall b len x,owns b len ->YB b len x ->memory t x=memory s x.
Proof.
intros owns M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S Row ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybl s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
destruct(Ybl s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(YeHs s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya7 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(SourceMember:List.In source(pre++target::tail))by(exact(proj2(middle_members pre tail target source)(or_intror Peer))).
destruct(YeIQ s hp owns(pre++tail)target source key(proj1(proj1 Gr source SourceMember))Peer ltac:(congruence)ltac:(congruence))as(Fit&Q).
destruct(YeIX s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
exists hp,top,target,(YdA target arrays).
exact(conj Ptr(conj P(conj Al(conj Span(conj Rq(conj Ready(conj(eq_sym Di)(conj(eq_sym Di)Origin)))))))).
Qed.
End Qb7S.

Module Qb7T.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb71 Qpq QrJ Qpv Qem.

Import Q95 Qau9 Qb7D Qb7E Qxb QfH Qes Qass QaO Qb7F Qzz Qar QZ Qcj Qdf Qb73 Qx5 QbR Qb74 Qjz QBf.
Local Abbreviation allocation:=(YhF false).
Import Qb7S QRS Qb3i Qbd QCS Qoh.
Theorem Yf0Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop)out:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgN s t X in mapped s ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc X s dir out) ->
(forall h r,Yo s h ->YaB s h r ->Yx r=dst ->forall c k,YZ r c k ->X c k) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhY s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCc Y t dir out) /\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\exists top q,Yo t top/\YaB t top q/\Yx q=dst/\forall b len,YZ q b len ->Y b len.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Run.
pose proof(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YerC s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YZQ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(Yf0Y s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybl s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya7 s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yx item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(Yezr X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>Yezu s t hp top X H T)).
intros b len a Phys Cell0;destruct(Yezo X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L&Width0&End).
apply(Ykj s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Width0 End);[|exact Cell0].
apply(proj1(Yfg(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Piece;exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones out p size Group AT Dir(Cov hp r H Ready Id p size Piece)(Sep r InR p size Piece)b len Phys).
- split;[exact W|]. exists top,q;refine(conj Hit(conj New(conj IdT _))).
exact(Yezv s t hp top X r q H Hit New(eq_trans IdT(eq_sym Id))Origin(Cov hp r H Ready Id)).
Qed.
End Qb7T.

Module Qb7U.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb71 Qpq QrJ Qpv Qem.

Import Q95 Qau9 Qb7D Qb7E Qxb QfH Qes Qass QaO Qb7F Qzz Qar QZ Qcj Qdf Qb73 Qx5 QbR Qb74 Qjz QBf.
Local Abbreviation allocation:=(YhF false).
Import Qb7S Qb3i Qbd QCS Qoh Qb7T Qno Qb9 QkX QRS Qass.
Theorem Yf0a {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
forall h r,Yo t h ->YaB t h r ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r)) ->
exists hp,Yo s hp/\YaB s hp r/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)).
Proof.
intros owns M Plain Addr Run top row Pt Rt EndName.
pose proof(proj1 Plain)as(h0&os&fs&ws&Hh&Al&Max&BL&TL&MF&Fst&Limit0&Bs&_).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions&Heat&IX).
assert(E:hp=h0)by(unfold Yo in H,Hh;rewrite H in Hh;now injection Hh);subst h0.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
pose proof(Strong q InQ(or_introl Old))as Rq.
destruct(YoQ s t bs(Yx q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&Tab&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);now rewrite Entry).
assert(Re:YaB en hp q)by(change(YaB(Yl en)hp q);rewrite Entry;exact Rq).
assert(Index:YaB en hp ix)by(change(YaB(Yl en)hp ix);rewrite Entry;exact Ready).
assert(Names:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false)).
{ change(FLOOKUP(globals(Yl t))(Yag false)=FLOOKUP(globals(Yl s))(Yag false)).
rewrite Exit,<-Entry;apply(YBU en fin ret Me Body);cbn;tauto. }
rewrite Names,Name in EndName;injection EndName as Id.
assert(Away:Yav(YZ ix)q).
{ apply YDt;intros b len c k S I;exact(IXapart b len c k(or_intror(or_intror(ex_intro _ q(conj InQ S))))I). }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx ix)off=Yj s(Yx ix)off).
{ intros off O;change(Yj(Yl t)(Yx ix)off=Yj(Yl s)(Yx ix)off);rewrite Exit,<-Entry.
set(tab:=Yx ix);assert(Seg:YZ ix tab 88)by(left;auto).
destruct(YaQ en hp ix Index)as(L&W0&Wide&Live);destruct(YcA en hp _ _ _ _ Live L Wide tab 88 Seg)as(Low&Size&End).
unfold Yj;apply(Ykj en fin hp q key(n2w 1)ret(YaQ en hp q Re)Pe Max Me Tab K V Body tab 88 _ Low Size End(proj1(Yfg _ _)Away _ _ Seg)).
assert(off+8<=88)by(cbn in O;lia);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(D:YBH t(Yx ix)=YBH s(Yx ix))by(unfold YBH,YNP;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:row=ix)by(rewrite<-(YqK t top row(YaQ t top row Rt)),<-Id,D;exact(YqK s hp ix(YaQ s hp ix Ready))).
subst row;exists hp;auto.
Qed.
End Qb7U.

Module Qb7V.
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
Import QGN QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qb3N Qb72 Qjz QBf Qpq Qdf Qb7F Qd7 Qb73 Qb71 Qpv QrJ Qb9 Qbj Qcj QbA QbR.
Lemma Yf0b {F}(s t:state 64 F)(lo:N)(hp tab:word 64):
lo<=w2n tab ->w2n tab+88<=w2n hp ->
(forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->
YBH t tab=YBH s tab.
Proof.
intros Low End Keep;assert(Fields:forall i,i+8<=88 ->Yj t tab i=Yj s tab i).
{ intros i Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold YBH,YNP;repeat rewrite Fields by lia;reflexivity.
Qed.
Theorem Yf0c input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall h r,Yo last h ->YaB last h r ->FLOOKUP(globals last)(Yag false)=Some(ValWord(Yx r)) ->
exists hp,Yo en hp/\YaB en hp r/\FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx r)).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
rewrite(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run)in NameT.
change(FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx r)))in NameT.
rewrite Name in NameT;injection NameT as Eq.
assert(End:w2n(Yx ix)+88<=w2n hp)by(exact(proj2(Yda en hp ix _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
assert(Er:r=ix)by(rewrite<-(YqK last h r(YaQ last h r R)),<-Eq, (Yf0b en last lo hp(Yx ix)ltac:(lia)End Old);exact(YqK en hp ix(YaQ en hp ix Ready))).
subst r;exists hp;auto.
Qed.
End Qb7V.

Module Qb7W.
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
Import QGN QkX Qh5 QBV Qb3H QeH QaA QaI Qar QbG Qsd Qsr Qty Qb3N Qb72 Qjz QBf Qpq Qdf Qb7F Qd7 Qb73 Qb71 Qpv QrJ Qb9 Qbj Qcj QbA QbR Qb7V Qbt QaQ QaR Qbd.
Theorem Yf0d input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall h r,Yo last h ->YaB last h r ->Yj last bs 72=Word(Yx r) ->
exists hp,Yo en hp/\YaB en hp r/\Yj en bs 72=Word(Yx r).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl en bs _ _ YaF B Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q old)by(rewrite Eq;apply in_elt);assert(InAll:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InAll(or_introl InQ))as Rq;pose proof(proj2 Slot)as Field;change(Yj en bs 72=Word(Yx q))in Field.
destruct Runtime as(heap0&os0&fs0&ws0&Ptr0&_&_&BL&TL&MF&Fst&Limit0&_).
assert(E:heap0=hp)by(unfold Yo in Ptr0,Ptr;rewrite Ptr in Ptr0;now injection Ptr0);subst heap0.
assert(Kept:Yj last bs 72=Yj en bs 72)by(unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(EqR:Yx q=Yx r)by congruence.
assert(Seg:YZ q(Yx q)88)by(left;auto).
assert(Own:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx(n2w 88)(w2n bs+80-88)).
{ left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(proj2(proj1 G q InAll)_ _ _ _ Own Seg)as Away;change(88+(w2n bs+80-88)<=w2n(Yx q) \/w2n(Yx q)+88<=88)in Away.
assert(End:w2n(Yx q)+88<=w2n hp)by(exact(proj2(Yda en hp q _ _ Rq Seg))).
assert(Er:r=q)by(rewrite<-(YqK last h r(YaQ last h r R)),<-EqR, (Yf0b en last lo hp(Yx q)ltac:(pose proof(proj1 Rq);unfold sourceBase in*;lia)End Old);exact(YqK en hp q(YaQ en hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qb7W.

Module Qb7X.
Import QaA Qn6.
Import Base Classical.
Import words.
Import panSem.
Import Qb78 Qb77 Qay6 QeH Qjz QBf Qdf QaI Qbj QaQ QaR QbQ QaW Qbb Qbt Qb9 Qad QaO Qaq Qfi Qa5 Qas QaH Qec QY QU Qae Qzz QnQ QCX.
Open Scope N_scope.

Import Q8l Qty Qez QkI Qem Qcj Qbs QGO Qd5 QRc Qdc QcF Qbd Qd2 Qb59.
Theorem Yf0e {F}(s t:state 64 F)bs tx msg fence first owns buf(X:word 64->N->Prop):
Y7 s bs tx msg fence first owns ->owns buf 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
Yjr s bs tx msg owns X ->Yjr t bs tx msg owns X.
Proof.
intros R Buf Low High Dom Byte Keep Cov.
pose proof R as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yevh s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply Keep;unfold YB in*;try lia.
pose proof(proj2(proj1 Gr r I)buf 64 b len Buf S);unfold YU in*;lia.
Qed.
Theorem Yf0f {F}(s t:state 64 F)bs tx msg fence first owns lo(X:word 64->N->Prop):
Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yjr s bs tx msg owns X ->Yjr t bs tx msg owns X.
Proof.
intros R Prefix Low Dom Byte Keep Cov.
pose proof R as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yevh s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YB in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(YcA s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len Prefix S)as Away;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qb7X.

Module Qb7Y.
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
Import QGN QkX Qh5 QBV Qb3H QeH QaA QaI Qar QbG Qsd Qsr Qty Qb3N Qb72 Qjz QBf Qpq Qdf Qb7F Qd7 Qb73 Qb71 Qpv QrJ Qb9 Qbj Qcj QbA QbR Qb7V Qbt QaQ QaR Qbd Qb7X QGO Qb7G Q65 Qdd.
Theorem Yf0g input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall X,Yjr en bs tx msg owns X ->Yjr last bs tx msg owns X.
Proof.
intros owns D start At Nib lo L F I U P Init Run Time X Cover.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest).
pose proof Runtime as(heap&os&fs&ws&Hh&A&Max&_).
assert(E:heap=hp)by(unfold Yo in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf0f en last bs tx msg fence first owns lo X Runtime _ L Dom Byte _ Cover).
- left;left;left;unfold Ybq;right;right;right;right;right;auto.
- intros h H a Lo End;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact(Old a Lo End).
Qed.
Theorem Yf0h {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBB p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->Yjr s bs tx msg owns X ->Yjr t bs tx msg owns X.
Proof.
intros owns Piece M K Low Hi T Run Cov.
destruct(Yf0G s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi T Run)as(_&_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf0e s t bs tx msg fence first owns buf X(proj1 T)_ Low Hi Dom Byte Words Cov).
left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
Qed.
End Qb7Y.

Module Q2o.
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
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj Qai QaV QfH Qb66 Qb7O Qb7L Qb3L QYf QiL Qb7P Qb7Q Q1x Qb7R QBf Qjz Qas Qaq Qad Qb7U Qb7V Qb7W QbR.
Definition YLj {F}(s t:state 64 F):=
forall h r,Yo t h ->YaB t h r ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r)) ->
exists hp,Yo s hp/\YaB s hp r/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)).
Lemma YCo {F}(s u t:state 64 F):
YLj s u ->YLj u t ->YLj s t.
Proof. intros A B h r H R N;destruct(B h r H R N)as(p&P&Q&T);exact(A p r P Q T). Qed.
Lemma YFQ {F}(s t:state 64 F):Yl t=Yl s ->YLj s t.
Proof.
intros E hp r P R Name;exists hp;split;[change(Yo(Yl t)hp)in P;now rewrite E in P|split;[change(YaB(Yl t)hp r)in R;now rewrite E in R|change(FLOOKUP(globals(Yl t))(Yag false)=Some(ValWord(Yx r)))in Name;now rewrite E in Name]].
Qed.
Definition Yf0i {F}(s:state 64 F)bs(X:word 64->N->Prop):=
forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len.
Lemma Yf0j {F}(s t:state 64 F)bs X:Yl t=Yl s ->Yf0i s bs X ->Yf0i t bs X.
Proof. intros E Old h r H R S;apply(Old h r);[change(Yo(Yl t)h)in H;now rewrite E in H|change(YaB(Yl t)h r)in R;now rewrite E in R|change(Yj(Yl t)bs 72=Word(Yx r))in S;now rewrite E in S]. Qed.
Import Qb7J Qb7Y QGO.
End Q2o.

Module Qb7Z.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qay6 Q8l Qb77 Qb78 Qes Qas QBv QrJ Qpq Qay4 Qay5 Qay3 QnQ Qaq Qa5 Qcj QaI Qkj QbR Qbj Qad Qae.

Open Scope N_scope.
Definition Yf0k {F}(s:state 64 F)dir buf packet:=
exists hp ix,Yo s hp/\FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YaB s hp ix/\
forall b len,YZ ix b len ->
w2n dir<=w2n b/\w2n b+len<=w2n buf/\YY2 s dir buf packet b len.

Theorem Yf0l {F}(s:state 64 F)prior dir buf packet:
YePI prior buf dir buf s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
w2n buf<=w2n packet ->Yf0k s dir buf packet.
Proof.
intros(hp&acc&ks&ns&ord&half&ix&H&A&FH&Hi&PB&GA&Base&AT&AS&GI&Width&Ready&Span&Sep)Name Low.
rewrite Name in GA;injection GA as<-.
assert(Protected:Y0s s hp dir(YZ ix)(YFM YYT)).
{ apply(Y2g _ _ _ _ _ ks ns ord half).
apply(Y8N s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply Y8i;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists hp,ix;refine(conj H(conj GI(conj Width(conj Ready _)))).
pose proof(YaQ s hp ix Ready)as(BaseIx&_&Str&Live).
intros b len Seg;destruct(Span b len Seg)as(L&End).
destruct(YcA s hp _ _ _ _ Live BaseIx Str b len Seg)as(B&Wide&Fit).
split;[exact L|split;[exact End|right]].
split;[exact B|split;[exact Wide|split;[left;lia|]]].
intros top Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split;[exact Fit|exists(YZ ix),(YFM YYT);split;[exact Protected|]].
exists b,len;exact(conj Seg(conj(N.le_refl _)(N.le_refl _))).
Qed.
End Qb7Z.

Module QM9.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qb7Z Qas QbR Qcj Qb9 Qae.

Open Scope N_scope.
Definition YMu {F}(s:state 64 F) (dir buf:word 64):=
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b len,YZ ix b len ->w2n dir<=w2n b/\ w2n b+len<=w2n buf.

Lemma Yf0m {F}(s:state 64 F)dir buf hp ix:
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->(forall b len,YZ ix b len ->w2n dir<=w2n b/\ w2n b+len<=w2n buf) ->
YMu s dir buf.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Ya7 s hp h ix q(YaQ s hp ix Ready)(YaQ s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.

Lemma Yf0n {F}(s:state 64 F)dir buf packet:
Yf0k s dir buf packet ->YMu s dir buf.
Proof.
intros(h&ix&H&Name&Width&Ready&Places);apply(Yf0m s dir buf h ix Name Ready).
intros b n Seg;destruct(Places b n Seg)as(L&End&_);auto.
Qed.
End QM9.

Module Qb7a.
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

Import Qbj Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QRc Qd5 QlS QXK Qbz Qty QeH Qdj Qfi Qem Qbb QqK Qayq QWe QVK QIP QiC Q77.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:=
YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Y4J s hp dir parts records zones(w2n fence) /\
forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Theorem Yf0o {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
w2n msg+176<=w2n(Yaa(memory s)msg 152) ->
w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)A K.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(more:=Yeak parts fence(w2n hp-w2n fence)).
destruct(Yeoq s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,Ycw parts records zones p len ->Ycw more records zones p len).
{ intros p len R;exact(Yeap _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[apply(Yeor _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(Yeos s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qb7a.

Module Qb7b.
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

Import Qbj Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QRc Qd5 QlS QXK Qbz Qty QeH Qfi Qem Qbb QqK Qayq QWe QVK Qb7a Qgb Qdj QfK Qzz Qati Qatn Qdf Qyk.
Lemma Yf0p {F}(s:state 64 F)hp dir parts records zones:
YcM s hp dir parts records zones ->Yj s dir 24=Word(n2w 0) ->
YcM s hp dir parts(fun _=>False)(fun _ _ _ _=>False).
Proof.
intros(H&Name&Low&Bounds&Index&Lists)Count.
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- destruct Index as[Empty|((keys&nodes&ord&half&pos&next&Apart&Ready&Nx&Twice&_) &_)].
+now left.
+pose proof(proj1(proj1 Ready))as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yj s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as<-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- constructor;intros;contradiction.
Qed.

Theorem Yf0q {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence packet bytes:
YEX s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
w2n fence<=w2n packet ->Yj s dir 24=Word(n2w 0) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Gap Count.
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall q len,Ycw parts records zones q len ->Ycw parts none empty q len).
{ intros q len(Cover&_);split;[exact Cover|split;intros;contradiction]. }
exists hp,parts,none,empty,old,fresh,index;do 18(split;[shelve|]).
{ intros p len S;left;pose proof(proj2 Reads index Name Ready p len S);lia. }
Unshelve. all:try assumption.
- exact(Yf0p s hp dir parts records zones Dir Count).
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[|exact(proj2 Reads)]|intros;contradiction].
intros p len[Q|[(R&_)|(ad&k&A&_)]];[exact(proj1 Reads p len(or_introl Q))|contradiction|contradiction].
Qed.

Theorem Yf0r {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
YEX s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj s dir 24=Word(n2w 0) ->
w2n msg+176<=w2n(Yaa(memory s)msg 152) ->
w2n(Yaa(memory s)msg 152)+88<=w2n(Yaa(memory s)msg 160) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap Catalog Count.
exact(Yf0o s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Tables Own Gap
(Yf0q s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qb7b.

Module QFm.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM Qayt Qas QbA Qa5.
Definition Yrt {F}(s:state 64 F)hp parts records zones ix:=
YaB s hp ix/\ forall b len,YZ ix b len ->Ycw parts records zones b len.
Theorem Yf0s {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv ix:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->reached YbN b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcM u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,Ycy key 20 a ->exists base len,parts base len/\YB base len a) ->
Yrt u hp parts records zones ix ->
exists top more rs zs,w2n hp<=w2n top<=w2n Yz/\Yo4 hp parts records zones more rs zs/\
YcM z top dir more rs zs/\ Yrt z top more rs zs ix.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand(Ready&Protect).
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv
M Base Root Target Look Build At Run Dir Al Bound Operand)as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|split]]].
- destruct Ready as(Low&Width&Stride&Contents);split;[exact Low|split;[exact Width|split;[exact Stride|]]].
apply(YfF u z hp top _ _ _(table_lanes ix)_ Contents(proj1 Grow)Width eq_refl
(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros p n a Seg Cell;exact(Keep p n a(Protect p n Seg)Cell).
- intros p n Seg;apply(YW6 hp parts records zones more rs zs p n(Protect p n Seg)
(proj2(Yda u hp ix p n Ready Seg))Step).
Qed.
End QFm.

Module Qb7c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qay6 Q8l Qb77 Qb78 Qes Qas QBv QrJ Qpq Qay4 Qay5 Qay3 QnQ Qaq Qa5 Qcj QaI Qkj QbR Qbj Qad Qae.

Open Scope N_scope.
Import Qb7b QcC Qdf Qem QFm QOS QCX Qfj QY Qb7Z Q6u QU QyQ Qaw.
Theorem Yf0t {F}(s:state 64 F)prior dir buf hp parts records zones:
YePI prior buf dir buf s ->
YcM s hp dir parts records zones ->Yj s dir 24=Word(n2w 0) ->
exists ix more,
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\Yau ix=60/\
(forall b len,parts b len ->more b len) /\
YcM s hp dir more(fun _=>False)(fun _ _ _ _=>False) /\
Yrt s hp more(fun _=>False)(fun _ _ _ _=>False)ix.
Proof.
intros(top&acc&ks&ns&ord&half&ix&H&A&FH&Hi&PB&GA&Base&AT&AS&GI&Width&Ready&Span&Sep)Dir Count.
destruct(Yf0p s hp dir parts records zones Dir Count)as(Hp&Name&Low&Bounds&Index&Lists).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
rewrite Name in GA;injection GA as<-.
pose(more:=fun b len=>parts b len \/YZ ix b len).
assert(Protected:Y0s s hp dir(YZ ix)(YFM YYT)).
{ apply(Y2g _ _ _ _ _ ks ns ord half).
apply(Y8N s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply Y8i;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists ix,more;split;[exact GI|split;[exact Width|split;[intros;now left|split]]].
- split;[exact Hp|split;[exact Name|split;[exact Low|split]]].
+intros b n[Part|Seg];[exact(Bounds b n Part)|].
destruct(YaQ s hp ix Ready)as(B&_&Str&Live).
exact(YcA s hp _ _ _ _ Live B Str b n Seg).
+split;[|constructor;intros;contradiction].
left;destruct Index as[(k&nd&o&h&Ly&Head&E&Min&Ak&An&Ao&End&Apart)|
((k&nd&o&h&pos&next&Apart&R&Nx&Twice&_) &_)].
*exists k,nd,o,h;split;[exact Ly|split;[exact Head|split;[exact E|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros p n[Part|Seg];[exact(Apart p n Part)|].
apply(Y8i(YZ ix)dir k nd o(2*h));[|exact Seg].
intros b len B c m C;apply(YI4 s hp dir _ _ parts c m b len Protected);[|exact B].
apply(YVx s hp dir parts(YFM YYT)k nd o h c m);[left;auto 12|exact C].
*pose proof(proj1(proj1 R))as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yj s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as<-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- split;[exact Ready|intros b n Seg;split;[exists b,n;split;[now right|split;lia]|split;intros;contradiction]].
Qed.
End Qb7c.

Module QBh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qay6 Q8l Qb77 Qb78 Qes Qas QBv QrJ Qpq Qay4 Qay5 Qay3 QnQ Qaq Qa5 Qcj QaI Qkj QbR Qbj Qad Qae.

Open Scope N_scope.
Import Qb7b QcC Qdf Qem QFm QOS QCX Qfj QY Qb7Z Q6u QU QyQ Qaw Qb7c Qjz QeH Qty Qd7 QBf Qx5.
Definition Ylu {F} X(s:state 64 F)dir packet hp parts records zones:=
YCc X s dir packet hp parts records zones/\ exists ix,
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\Yrt s hp parts records zones ix.
Theorem Yf0u {F}(s:state 64 F)prior bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCc X s dir packet) ->
YePI prior buf dir buf s ->Yj s dir 24=Word(n2w 0) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(Ylu X s dir packet).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &origin&registry&regions&Inv&Ac&Private) &IX)Slab Count.
destruct(Yf0t s prior dir buf hp parts records zones Slab D Count)
as(ix&more&Named&Size&Extend&Dir&Protected).
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall b len,Ycw parts records zones b len ->Ycw more none empty b len).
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

Lemma Y9n {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X s dir packet) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCc X s dir packet).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&Storage&_) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat Storage)|exact IX].
Qed.
End QBh.

Module Qb7d.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QaA Qtc QbR QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ Qes QBh QFm.
Lemma YIs {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl t=Yl s ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X s dir packet) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X t dir packet).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) & (origin&registry&regions&Before&Accounts&Private) &ix&Named&Width60&Live&Guard) &IX)].
assert(Move:forall h reg rs,YcY s h reg rs ->YcY t h reg rs).
{ intros h reg rs G;eapply YkD;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:Ylu X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(Yqt X origin s t hp registry regions packet Frame Before)|split;[change(Yjg(Yl t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(YaB(Yl t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YAC _ _ _ _ _ _) /\ _=>split;[|exact After]end.
all:try match goal with|- _/\ YAC _ _ _ _ _ _=>
split;[exact Packet|eapply Yeb4;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yt1 s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End Qb7d.

Module QzK.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qas QbR Qcj Qb9 Qac.
Definition Yro {F}(s t:state 64 F):=
forall top item,Yo t top ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item)) ->YaB t top item ->
exists hp,Yo s hp/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx item)) /\YaB s hp item.
Lemma Yf0v {F}(s t:state 64 F)hp top r:
Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx r)) ->YaB s hp r ->
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx r)) ->YaB t top r ->
Yro s t.
Proof.
intros P A B C D h q _ N R;assert(q=r)by(apply(Ya7 t h top q r(YaQ t h q R)(YaQ t top r D));rewrite C in N;now injection N).
subst q;exists hp;auto.
Qed.
Lemma YCW {F}(s t:state 64 F):Yl t=Yl s ->Yro s t.
Proof.
intros E hp r H N R;exists hp;split;[change(Yo(Yl t)hp)in H;now rewrite E in H|split;[change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx r)))in N;now rewrite E in N|change(YaB(Yl t)hp r)in R;now rewrite E in R]].
Qed.
Lemma YEs {F}(s t u:state 64 F):Yro s t ->Yro t u ->Yro s u.
Proof. intros A B h r H N R;destruct(B h r H N R)as(p&P&G&Ready);exact(A p r P G Ready). Qed.
End QzK.

Module Qb7e.
Import Base.
Import words.
Import panSem.
Import Qdf Qpq QBv Qzz QEv Q2w QOS QCX QyQ QnQ Qad.
Open Scope N_scope.

Definition Yf0w(P Q:word 64->N->Prop)b len:=P b len \/Q b len.

Theorem Yf0x {F}(s:state 64 F)hp dir P Q records extra az bz:
YcM s hp dir P records az ->YcM s hp dir Q extra bz ->
YcM s hp dir(Yf0w P Q)(fun p=>records p/\extra p)(YGu az bz).
Proof.
intros D E;pose proof(YezN s hp dir P Q records extra az bz D E)as(H&Name&Low&PB&I&Lists).
destruct E as(_&_&_&QB&J&_).
set(vals:=fun p=>records p/\extra p).
pose proof(I:Y0s s hp dir P(Ye5N s P(fun _ p=>vals p)))as AI.
pose proof(J:Y0s s hp dir Q(Ye5N s Q(fun _ p=>extra p)))as AJ.
destruct(YJO _ _ _ _ _ AI)as(ks&ns&ord&half&AT).
split;[exact H|split;[exact Name|split;[exact Low|split]]].
- intros b len[B|B];auto.
- split.
+apply(Y2g _ _ _ _ _ ks ns ord half).
eapply Y8N;[exact AT|reflexivity|reflexivity|reflexivity|intros;reflexivity| |].
*apply Y8i;intros b len[B|B]c k S.
-- exact(YI4 s hp dir _ _ _ c k b len AI(YVx _ _ _ _ _ _ _ _ _ _ _ AT S)B).
-- exact(YI4 s hp dir _ _ _ c k b len AJ(YVx _ _ _ _ _ _ _ _ _ _ _ AT S)B).
*intros v V u Agree;exact(V s(fun _ _ _ _ _=>eq_refl)).
+destruct Lists as[L R C A Pairs Limit];constructor;try assumption.
*intros ad Known;destruct(R ad Known)as(b&n&B&Lo&Hi);exists b,n;split;[now left|auto].
*intros ad k b n Known Z;destruct(C ad k b n Known Z)as(x&m&B&Lo&Hi);exists x,m;split;[now left|auto].
Qed.
End Qb7e.

Module Qb7f.
Import Base Classical.
Import words.
Import panSem.
Import QEv QeH Qjz QBf Qdf QaI QqK Qd7 Qem QyQ Qty Qez QkI Qx5 Qaq QPU Qad QY Qae.
Open Scope N_scope.

Import finite_map.
Import Qb7e QBh QFm QbR Qas.
Theorem Yf0y {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X hp privateParts privateRecords privateZones ix:
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YCc X s dir packet) ->
YcM s hp dir privateParts privateRecords privateZones ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->Yrt s hp privateParts privateRecords privateZones ix ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X s dir packet).
Proof.
intros(T&h&parts&records&zones&old&fresh&index&H&Dir&B&Tx&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &origin&registry&R&Before&Accounts&Own) &IX)
Private Named Size(Live&Guard).
pose proof(proj1 Private)as P;unfold Yo in H,P;rewrite H in P;injection P as<-.
set(rs:=fun p=>records p/\privateRecords p);set(zs:=YGu zones privateZones).
assert(Protect:forall b k,Ycw parts records zones b k ->Ycw(Yf0w parts privateParts)rs zs b k).
{ intros b k(C&A&Z);split;[destruct C as(q&m&Q&L&U);exists q,m;split;[now left|auto]|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v&size&Known&Lower&Upper)_];destruct(Z p j v size O Known);unfold YU;lia. }
assert(JoinDir:YcM s h dir(Yf0w parts privateParts)rs zs)by exact(Yf0x s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:Yv1 dir rs zs floor).
{ destruct Floor as(Low&FloorRecord&Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q&len&Known&L&U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YAC s h(Yf0w parts privateParts)rs zs msg).
{ destruct Heat as(C&warm&W&Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(PeerLive&Tab);split;[exact PeerLive|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:YkY registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR&PZ);split;[intros p[O _];exact(PR p O)|].
intros b len(p&j& [O _] & (q&size&Z&Low&High) &_).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YU;lia. }
split;[exact T|exists h,(Yf0w parts privateParts),rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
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
destruct(ListApart ad k v size Known Z);unfold YU;lia.
Qed.
End Qb7f.

Module Qb7g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarS QMJ Qbt QbQ QaW Qbb Qas QbA Qa5 QZ Qaq Qyw QaQ.
Open Scope N_scope.
Import Parameters.
Import Qar Qes QeR QaI QbR Qbs QkX Qfi QlS Qdz QarZ Qad Qb35 QaO.
Definition builder_indices_apart ac st:=Yav(YZ ac)st.
Lemma Yf0z ac st:builder_indices_apart ac st ->builder_indices_apart st ac.
Proof. intros A b n c k S T;specialize(A c k b n T S);unfold YU in*;tauto. Qed.
Lemma Yf10 {F}(s t:state 64 F)hp top a b a':
YaB s hp b ->YaB t top a' ->Yx a'=Yx a ->
(a'=a \/w2n hp<=w2n(array_keys(table_arrays_at a'))) ->
builder_indices_apart a b ->builder_indices_apart a' b.
Proof.
intros R A Addr Rel Before base len p k S P.
destruct(Yeow t hp top a a' base len A Addr Rel S)as[Old|New];[exact(Before base len p k Old P)|].
destruct(Yda s hp b p k R P);right;lia.
Qed.
End Qb7g.

Module Qb7h.
Import QzK.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb71 Qpq QrJ Qpv Qem.

Import Q95 Qau9 Qb7D Qb7E Qxb QfH Qes Qass QaO Qb7F Qzz Qar QZ Qcj Qdf Qb73 Qx5 QbR Qb74 Qjz QBf.
Local Abbreviation allocation:=(YhF false).
Import Qb7S QRS Qb3i Qbd QCS Qoh Qb7T QM9 QBh Qb7f Qb7g Qbz Qaxi Qje.
Definition Yf11 {F}(s:state 64 F)dst:=
forall hp ix r,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->YaB s hp r ->Yx r=dst ->builder_indices_apart r ix.
Theorem Yf12 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgN s t X in mapped s ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yx r=dst ->forall c k,YZ r c k ->X c k) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhY s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YMu s dir buf ->Yf11 s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet) /\
Yro s t/\ YMu t dir buf/\Yf11 t dst/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yf0Z s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(Yei s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YerC s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YZQ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(Yf0Y s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item0&Named&Width60&Ready60&Guard) &IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YJO s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybl s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya7 s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yx item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item0))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item0).
{ destruct Ready60 as(Base&Wi&Wide&Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(Yha _ _ _ _ _ _ Live Base Wide b len Seg)as(L&Size0&End).
apply(Ykj s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(Yfg(YZ item0)r)(Yf0z r item0 Separated)b len Seg). }
split;[|split;[exact(Yf0v s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(Yf0m t dir buf top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(Yf0y t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yezn s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(Yezo X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Ykj s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(Yfg(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(Y4c X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Ya7 t h top ix' item0(YaQ t h ix' ReadyI)(YaQ t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Ya7 t h top r' q(YaQ t h r' ReadyR)(YaQ t top q New));congruence).
subst ix' r';exact(Yf10 s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold Yaa;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&TF&_);unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qb7h.

Module Qb7i.
Import QzK.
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
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoh QlS Qib Qfj QsC Qau3.
Import SourceSemantics Parameters.
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb71 Qpq QrJ Qpv Qem.

Import Q95 Qau9 Qb7D Qb7E Qxb QfH Qes Qass QaO Qb7F Qzz Qar QZ Qcj Qdf Qb73 Qx5 QbR Qb74 Qjz QBf.
Local Abbreviation allocation:=(YhF false).
Import Qb7S QRS Qb3i Qbd QCS Qoh Qb7T Qno Qb7h QM9 QBh Qb7d Qbz.
Lemma Yf13 {F}(s t:state 64 F)dir buf:
Yl t=Yl s ->YMu s dir buf ->YMu t dir buf.
Proof. intros E Old h r P N R;apply(Old h r);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx r)))in N;now rewrite E in N|change(YaB(Yl t)h r)in R;now rewrite E in R]. Qed.
Lemma Yf14 {F}(s t:state 64 F)dst:
Yl t=Yl s ->Yf11 s dst ->Yf11 t dst.
Proof. intros E Old h ix r P N A B Id;apply(Old h ix r);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)))in N;now rewrite E in N|change(YaB(Yl t)h ix)in A;now rewrite E in A|change(YaB(Yl t)h r)in B;now rewrite E in B|exact Id]. Qed.
Theorem Yf15 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
YMu s dir buf ->Yf11 s(Yaa(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
Yro s t/\YMu t dir buf/\Yf11 t(Yaa(memory t)bs 72) /\Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y,(forall b len,X b len ->Y b len) /\YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet) /\
forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->forall b len,YZ r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h&os&fs&ws&_&_&_&BL&TL&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ s t bs(Yx q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YIs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yo en h ->YaB en h r ->Yx r=Yx q ->forall b len,YZ r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yo(Yl en)hp)in P;now rewrite Entry in P|change(YaB(Yl en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:Yaa(memory s)bs 72=Yx q)by(change(theWord(Yj s bs(record_offset YaF))=Yx q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(Yf12 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(Yf13 s en dir buf Entry Span)(Yf14 s en _ Entry Away)Body)
as(FinalIx&Origin&SpanF&ApartF&ReadF).
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(Yf0Z en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final&W&top&row&Hp&R&Id&All).

set(Y:=YgN en fin X)in*.
assert(Cell:Yj fin bs 72=Yj en bs 72).
{ unfold Yj;apply(W bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:Yaa(memory t)bs 72=Yx q).
{ change(Yaa(memory(Yl t))bs 72=Yx q);rewrite Exit;unfold Yaa;change(theWord(Yj fin bs 72)=Yx q);rewrite Cell;change(theWord(Yj en bs(record_offset YaF))=Yx q);rewrite D;reflexivity. }
split;[exact(YEs s en t(YCW s en Entry)(YEs en fin t Origin(YCW fin t Exit)))|].
split;[exact(Yf13 fin t dir buf Exit SpanF)|split;[rewrite BindT;exact(Yf14 fin t _ Exit ApartF)|split]].
- change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YIs fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:YaB fin hp r)by(change(YaB(Yl t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yj fin bs 72=Word(Yx r))by(change(Yj(Yl t)bs 72=Word(Yx r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Ya7 fin hp top r row(YaQ fin hp r Rf)(YaQ fin top row R));change(Yj en bs 72=Word(Yx q))in D;congruence).
subst r;exact All.
Qed.
End Qb7i.

Module Qb7j.
Import QzK Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import QGN Qcj QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qb3N Qb72 Qjz QBf Qpq Qdf Qb7F Qd7 Qb73 Qb71 Qpv QrJ Qb7R QM9 Qb7f QBh Qbz Qaxi QbR Qje Qa5.
Theorem Yf16 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X en dir packet) ->
YMu en dir buf ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdN last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X last dir packet) /\ Yro en last/\ YMu last dir buf/\Yaa(memory last)tx 40=Yaa(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(Yf0X input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(Yei en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YeqO input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJO en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yho after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:Yv1 dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YjQ en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base&W&Wide&Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;pose proof(Slab b len Seg);pose proof(Yha _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD&_);apply Keep;unfold YB in C;lia. }
split;[|split;[exact(Yf0v en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(Yf0y last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Ypj en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:Yezn en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(Yf0F X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yezo X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YB in C;lia.
- exact(Yf0m last dir buf next item NamedT Ret(Span hp item H Named Ready60)).
- unfold Yaa;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h&os0&fs0&ws0&Ptr&A&Lim&BT&TF&FM&MF&FP&_);
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb7j.

Module Qb7k.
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

Import Qlr Qanu Qana QuS Qfe Qbs QeR Qfr Qae Qad.
Theorem Yf17 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b first bs pl rows n bo arr lo buf hp,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl b/\
(first=sys \/Y2l YkN b YoU first sys) /\
sourceBase<=w2n bs/\FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\YFt first bs pl rows n bo arr/\
w2n YG<=w2n bs/\w2n(YE bs)+64<=w2n arr+128/\
initialized_builder_tables first lo buf YvL/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
88<=w2n lo/\sourceBase<=w2n lo/\Yo first hp/\w2n buf+64<=w2n hp<=w2n Yz.
Proof.
intros D start Sys Cut U P.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D):mapped start)as M.
destruct(YczA input ctxt s0 k sys lower D Sys Cut U P)
as(b&first&hdr&bo&arr&pl&rows&n&bs&At&First&Same&Which&J&W&Key&Hb&Block&Builders).
pose proof(Yn _ _ _ _ _ _ At First)as Root.
pose proof(YczJ b first hdr bs pl rows n bo arr Same W Block Key Hb
(Ymz input ctxt s0 k first _ first D Root(reached_root _ _))J Builders)as Prepared.
destruct(Yduy input ctxt s0 k sys lower D Sys Cut U P)
as(b0&top&ws&wslo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YfG start b b0(proj1 M)At Site)as<-.
destruct Layout as(_&_&Front&Early&_&Ws&_&Base&_);destruct W as(_&B&_&_&Rlo&Rend&_).
rewrite B in Base;injection Base as<-;pose proof(proj1 O)as Before.
pose proof(proj1(proj2 Block))as BsKey;destruct Builders as(lo&buf&hp&Earlier&Ptr&Al&Size&Buf&Built).
destruct J as(h&key&log&rec&tab&_&_&_&_&_&_&_&Sep&_).
exists b,first,bs,pl,rows,n,bo,arr,lo,buf,hp;refine(conj At(conj First(conj Same(conj Which(conj _(conj _(conj Prepared(conj _(conj _(conj Built(conj Buf(conj _(conj _(conj Ptr Size))))))))))))));try lia.
change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B.
Qed.
End Qb7k.

Module Qb7l.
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

Import Qlr Qanu Qana QuS Qfe Qbs QeR Qfr Qae Qad QbO QHz QHm QG4 Qco Qb7k.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QHY QcU Qdn.
Definition Yf18 {F}(start first:state 64 F)lower lo buf:=
YePZ sys_body first first lo buf(strlit "process_message_call") \/
(exists previous,lower=previous+1/\YePt start first lower lo buf).
Theorem Yf19 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body sys ->lower<=clock sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b first lo buf,reached QG.entry_call start YaV b/\reached YaV b sys_body first/\
Yl first=Yl b/\(first=sys \/Y2l YkN b YoU first sys) /\
initialized_builder_tables first lo buf YvL/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
sourceBase<=w2n lo/\(exists hp,Yo first hp/\w2n buf+64<=w2n hp<=w2n Yz) /\
forall fin rv,lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
Yf18 start first lower lo buf ->
exists before last,reached sys_body first Yfc before/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\YFG first lo buf before.
Proof.
intros D start Sys Cut U P.
destruct(Yf17 input ctxt s0 k sys lower D Sys Cut U P)
as(b&first&bs&pl&rows&n&bo&arr&lo&buf&hp&At&First&Same&Which&Low&Bs&Prepared&Front&Key&Builder&Buf&Lo&BaseLo&H&Size).
pose proof(Yn _ _ _ _ _ _ At First)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Init:YFG first lo buf first).
{ split;[exact(path_mapped _ _ _ _ M Root)|split;[reflexivity|split;[intros a _ _;reflexivity|exists hp;split;[exact H|lia]]]]. }
exists b,first,lo,buf;refine(conj At(conj First(conj Same(conj Which(conj Builder(conj Buf(conj BaseLo(conj(ex_intro _ hp(conj H Size))_)))))))).
intros fin rv Time Run[Msg|(prev& -> &Sites)].
- exact(YePo input ctxt s0 k first fin lower bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Msg).
- exact(YeQ0 input ctxt s0 k first fin prev bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Sites).
Qed.
End Qb7l.
