From Candidate Require Import ProofBatch0054 ProofBatch0055 ProofBatch0043 ProofBatch0047 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0022 ProofBatch0016 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0056 ProofBatch0012 ProofBatch0011 ProofBatch0003 ProofBatch0045 ProofBatch0030 ProofBatch0060 ProofBatch0057 ProofBatch0058 ProofBatch0059 ProofBatch0007 ProofBatch0008 ProofBatch0021 ProofBatch0031 ProofBatch0028 ProofBatch0063 ProofBatch0010 ProofBatch0017 ProofBatch0025 ProofBatch0032 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module QaKz.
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
Import Qbf QaG Qc8.
Import Q9o QeE Qcd Qjc QaDK.
Import Qamo QXN QasJ.
Theorem YlnQ input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YnP en hp bo out bs r ->YaM en hp r ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
w2n YF<=w2n bs ->w2n bs+80<=w2n(Yv r) ->
YDG en(YD7 bs r) ->
evaluate(Yck,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,Yo last next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
YaM last next r /\YnP last next bo out bs r.
Proof.
intros D start Sys Here U P Row Link Hp Al Hi Floor Before Sites Run Time;pose proof(Yn _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs & (SlotD & SlotV) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
assert(Old:forall b n a,YD7 bs r b n ->YA b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower(YD7 bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L & Width & Wide & Content);exact(Ycu en hp _ _ _ _ Content L Wide b n Seg). }
destruct(Yhk Yck en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Yck,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(New:YaM last next r).
{ apply(YpT last hp next r(proj1 Span));apply(Yed en last hp r Link Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L & Width & Wide & Content).
destruct(Ycu en hp _ _ _ _ Content L Wide b n Seg)as(_ & _ & Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_ & _ & _ & _ & _ & pos & nx & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[exact New|]]]].
split;[rewrite(Yao _ _(proj1 Qc8.block_pointer_after_init) (Yck,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yj in *;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YA|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact(proj1 New)|auto]]]].
Qed.
End QaKz.

Module QaC2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaI QaG Qar Qaq Qa4.
Open Scope N_scope.

Import Q9o.
Import Qac Qk2 QY.
Lemma Y4i {F}(s t:state 64 F)cap bo out bs r:
Yl t=Yl s ->YnP s cap bo out bs r ->YnP t cap bo out bs r.
Proof.
intros Frame(Bs & (D & W) & BL & BH & Lo & (Base & Width & Wide & Content) & Stride & Outside & Miss & Sep).
pose proof(f_equal(@memory 64 F)Frame)as Mem;change(memory t=memory s)in Mem.
pose proof(f_equal(@globals 64 F)Frame)as Gl;change(globals t=globals s)in Gl.
pose proof(f_equal(@memaddrs 64 F)Frame)as Dom;change(memaddrs t=memaddrs s)in Dom.
pose proof(f_equal(@be 64 F)Frame)as Byte;change(be t=be s)in Byte.
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj in *;now rewrite Mem]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[|auto]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s t cap cap _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End QaC2.

Module QaDm.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT.
Lemma Yf80 {F} root(start:state 64 F)a buf rec p:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
YAK p ->YaV9 root start a buf rec p.
Proof.
intros M Fit Away Piece s t At K R Run.
destruct(YKu s t buf p Piece(YN _ _(proj1 M)_ _ At)K Fit Run)as(_ & Words).
apply Words;exact Away.
Qed.
Theorem YiJ7 {F}(storage:bool)root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->w2n a+8<=w2n rec ->w2n rec+YaWa storage<=dimword 64 ->
(forall(vs:list(panSem.v 64))body ls rt en u val,
lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
YdAa root start a buf rec(YbsI storage).
Proof.
intros M Buffer Key Old Fit Setter;destruct storage;cbn[YaWa]in Fit;
cbn[YbsI YdhM Yh guestFn_idx_start_account guestFn_idx_start_storage body].
all:repeat first[apply Yi8T;[reflexivity|reflexivity|reflexivity| |]|apply Yf82;[reflexivity|reflexivity| |]|
apply Yf81|apply Yi8U|
solve[apply(Yf80 root start a buf rec _ M Buffer Key);unfold YAK;auto 6]|
solve[apply(Yi8N root start a buf rec M Setter)]|
solve[eapply(Ycpk root start a buf rec _ M Old Fit 0);lia]|
solve[eapply(Ycpk root start a buf rec _ M Old Fit 8);lia]|
solve[eapply(Ycpk root start a buf rec _ M Old Fit 16);lia]|
solve[eapply Yi8M;first[exact M|exact Old|exact Fit|lia];lia]|
solve[eapply Yi8O;first[exact M|exact Key|exact Old|exact Fit|lia]]].
all:intros st t At K R Run.
all:first[exact(YezL st t rec a(YN _ _(proj1 M)_ _ At)R Fit Old Run)|
eapply(YezJ st t rec _ a(YN _ _(proj1 M)_ _ At)R Fit Old);exact Run].
Qed.
End QaDm.

Module QKs.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QaDm Qvd.
Import QaC2.
Definition Ydk8(storage:bool):=if storage then strlit "get_pre_tx_storage" else strlit "get_pre_tx_account".
Definition YP9(storage:bool):=Yh(if storage then guestFn_get_pre_tx_storage else guestFn_get_pre_tx_account).
Definition Yq2(storage:bool):=
DecCall(if storage then strlit "v" else strlit "pre")(if storage then Comb[One;One;One;One]else One)(Ydk8 storage)
(if storage then[Var Local(strlit "addr");Var Local(strlit "key")]else[Var Local(strlit "addr")])(Yhh storage).
Theorem Yamc {F}(storage:bool)root(start s t:state 64 F)addr buf rv:
code start=Yi ->reached root start(Yq2 storage)s ->
Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->
evaluate(Yq2 storage,s)=(Some(panSem.Return rv),t) ->
exists getter mid pre last val,reached root start(YP9 storage)getter /\
Yl getter=Yl s /\Ya getter(strlit "addr")addr /\
evaluate(YP9 storage,getter)=(Some(panSem.Return val),mid) /\
reached root start(Yhh storage)pre /\Yl pre=Yl mid /\
Ya pre(strlit "kb")buf /\evaluate(Yhh storage,pre)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\clock t=clock last /\clock last<=clock mid.
Proof.
intros C At Addr Buf Run;unfold Yq2 in At,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(YN _ _ C _ _ At)in Look.
destruct storage;cbn[Ydk8]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args.
- destruct(FLOOKUP(locals s)(strlit "key"))as[key|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YP9 true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
- injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_account")=Some([(strlit "addr",One)],(YP9 false,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
Qed.
End QKs.

Module QbF8.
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
Import Qbf QaG Qc8.
Import Q9o QeE Qcd Qjc QaDK.
Import Qip QfO QaC2 Qsz.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YDd;eassumption]]. Qed.
End QbF8.

Module QaNj.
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
Import Qbf QaG Qc8.
Import Q9o QeE Qcd Qjc QaDK.
Import QaKz Qamo QasJ QXN Qip QfO QaC2 Qsz.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YDd;eassumption]]. Qed.
End QaNj.

Module QaNS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Q9o QaDK QaG QZ Qar Qaq QaI QY Qa4 Qad Qmy Qsz QhU Qah QaCc Qjc Qoi Qcd QT QQ QU Qae.
Open Scope N_scope.

Import QV0.
Import Q3n QaL ProtectedGlobal QasJ Qc7 Qbf QeE.
Theorem Ygfu {F}(s t:state 64 F)p buf hp bs bo out r:
YAK p ->mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
YnP s hp bo out bs r ->YaM s hp r ->Yo s hp ->
(forall b n,YD7 bs r b n ->YS b n buf 64) ->
evaluate(p,s)=(None,t) ->
locals t=locals s /\Yo t hp /\YaM t hp r /\YnP t hp bo out bs r.
Proof.
intros Piece M K Fit Row Link H Apart Run.
destruct(YKu s t buf p Piece(proj1 M)K Fit Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall b n a,YD7 bs r b n ->YA b n a ->memory t a=memory s a).
{ intros b n a Region[Low End];specialize(Apart b n Region);unfold YS in Apart;apply Around;lia. }
assert(Linked:YaM t hp r).
{ apply(Yed s t hp r Link Dom Byte);intros b n a Seg Cell;exact(Keep b n a(or_intror Seg)Cell). }
split;[exact Loc|split;[unfold Yo;now rewrite Same|split;[exact Linked|]]].
destruct Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold Yj in *;rewrite(Keep bs 80 _(or_introl(conj eq_refl eq_refl)));[exact Old|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact(proj1 Linked)|auto]]]].
Qed.
End QaNS.

Module QaHV.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QaDm Qvd.
Import QaNS QKs Q9o QaC2 Qcd QasJ Qs5 QKy Qac Qaq QaM.
Lemma Yb03 {F} root(start s t:state 64 F)g e p ret:
reached root start(Seq(If g(panLang.Return e)Skip)p)s ->
evaluate(Seq(If g(panLang.Return e)Skip)p,s)=(Some(panSem.Return ret),t) ->
Yl t=Yl s \/(reached root start p s /\evaluate(p,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g(panLang.Return e)Skip,s))as[[z|]u]eqn:E in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E;destruct(negb _)in E;
[pose proof(return_state _ _ _ _ E)as ->;reflexivity|rewrite(evaluate_eqn Skip)in E;discriminate E].
- assert(Eq:u=s).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E]. }
subst u;right;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))|exact Run].
Qed.
Section Prefix.
Context {F:Type}(storage:bool)(root:prog 64)(start:state 64 F)(hp bs bo out:word 64)(r:Qar.table_instance)(buf addr:word 64).
Definition YbsD(s:state 64 F):=Yo s hp /\YaM s hp r /\YnP s hp bo out bs r.
Lemma Ycpc s t:Yl t=Yl s ->YbsD s ->YbsD t.
Proof.
intros Frame(H & L & R);split;[change(Yo(Yl t)hp);now rewrite Frame|split;[exact(YhL s t hp r Frame L)|exact(Y4i s t hp bo out bs r Frame R)]].
Qed.
Definition Yi8P(t:state 64 F)rv:=YbsD t \/exists en last,
reached root start(Yq2 storage)en /\YbsD en /\Ya en(strlit "addr")addr /\Ya en(strlit "kb")buf /\
evaluate(Yq2 storage,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\clock t=clock last.


Definition prefix_ok p:=forall(s t:state 64 F)rv,reached root start p s ->YbsD s ->
Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Yi8P t rv.
Context(M:mapped start)(Fit:w2n buf+64<=dimword 64)(Apart:forall b n,YD7 bs r b n ->YS b n buf 64).




End Prefix.
End QaHV.

Module QbtR.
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
Import Qbf QaG Qc8.
Import Q9o QeE Qcd Qjc QaDK.
Import QaKz Qamo QasJ QXN Qip QfO QaC2 Qsz.
Import QKs QbF8 QaNj Qvd QbM.
Import QaHV Qew.
Definition builder_index_body(storage:bool):=Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
End QbtR.

Module Qa1P.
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
Import Qbf QaG Qc8.
Import Q9o QeE Qcd Qjc QaDK.
Import QaKz Qamo QasJ QXN Qip QaC2 Qsz.
Import QKs QbF8 QaNj Qvd QbM.
Import QaHV Qew.
Import QbtR.
Import QiW Qei Qcg QdF QaW QfO QmM.
Definition YhRk {F}(s:state 64 F)bs bo out tab:=
exists hp r,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\Yv r=tab /\
YaM s hp r /\YnP s hp bo out bs r /\w2n bo+72<=w2n hp /\w2n out+48<=w2n hp.


Definition YhQL:=map strlit["get_code";"add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"].
End Qa1P.

Module Qarn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbw QbU QaL Qax Qjb Qo2 Qaf QdF QiW Qfo Qt4.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qh3 Qch QfT QcT Qao QU.
Local Abbreviation getcode := (Yh guestFn_get_code).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition Ydv2(p:prog 64) :=
match p with Call _ f args | DecCall _ _ f args _ =>
YJk f && negb(Y8b transaction_code args)
| _ => false end.
Definition Yh5f := Eval vm_compute in grow_preparation 14[strlit "get_code"].
Definition YfEX f := existsb(fun g=>bool_decide(f=g))Yh5f.
Example code_set_sites_checked:
forallb(YaE Ydv2 YfEX)(functions guestAst)=true /\
excludes_site Ydv2 YfEX getcode=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qarn.

Module Qaq9.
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
Local Abbreviation body:=(Yh guestFn_get_code).





Definition YaME := List.tl YhQL.
End Qaq9.

Module Qa8c.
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
Import Qch Qax QN QJ Qcg QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YebN(p:prog 64):=match p with
|DecCall _ _ first _(DecCall _ _ second[_;Const width;_]_)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
Definition YefU(f:funname):=bool_decide(f=strlit "add_balance_change").
Example balance_change_entry_checked:
forallb(YqF YebN YefU)(functions guestAst)=true /\
forallb(YaE(YhI YebN(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YkrP {F}(s en:state 64 F):
code s=Yi ->reached YbG s(Yh guestFn_add_balance_change)en ->
exists val,FLOOKUP(locals en)(strlit "post_balance")=Some val /\shape_of val=Comb[One;One;One;One].
Proof.
intros C At;destruct balance_change_entry_checked as(Decl & Parents).
destruct(Ygb YebN(fun _=>false)YefU Decl Parents YbG s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold YefU in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(Yh guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
eexists;split;[reflexivity|symmetry;assumption].
Qed.
End Qa8c.

Module Qa8d.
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
Import Qch Qax QN QJ Qcg QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeLA(p:prog 64):=match p with
|DecCall _ _ first _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ second[_;Const width]_))))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_push") &&(w2n width=?16)
|_=>false end.
Definition Yef0(f:funname):=bool_decide(f=strlit "add_nonce_change").
Example nonce_change_entry_checked:
forallb(YqF YeLA Yef0)(functions guestAst)=true /\
forallb(YaE(YhI YeLA(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yks6 {F}(s en:state 64 F):
code s=Yi ->reached YbG s(Yh guestFn_add_nonce_change)en ->
exists idx val,Ya en(strlit "idx")idx /\ Ya en(strlit "new_nonce")val.
Proof.
intros C At;destruct nonce_change_entry_checked as(Decl & Parents).
destruct(Ygb YeLA(fun _=>false)Yef0 Decl Parents YbG s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold Yef0 in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(Yh guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qa8d.

Module Qa9r.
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
Import Qch Qax QN QJ Qcg QT QU Qaf.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yeiq(p:prog 64):=match p with
|DecCall _ _ first _(DecCall _ _ second[_;Const width;_]_)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?24)
|_=>false end.
Definition YefV(f:funname):=bool_decide(f=strlit "add_code_change").
Example code_change_entry_checked:
forallb(YqF Yeiq YefV)(functions guestAst)=true /\
forallb(YaE(YhI Yeiq(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ykr4 {F}(s en:state 64 F):
code s=Yi ->reached YbG s(Yh guestFn_add_code_change)en ->
exists c n,Ya en(strlit "code")c /\Ya en(strlit "code_len")n.
Proof.
intros C At;destruct code_change_entry_checked as(Decl & Parents).
destruct(Ygb Yeiq(fun _=>false)YefV Decl Parents YbG s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold YefV in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qa9r.

Module QaZT.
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
Import Qch Qax QN QJ Qcg QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yblw(p:prog 64):=match p with
|DecCall _ _ first _(Dec _ _ _(DecCall _ _ second _(Dec _ _ _(Seq _(DecCall _ _ third[_;Const width;_]_)))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "htab_get") &&bool_decide(third=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
End QaZT.

Module QbF9.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA Qbd.
Definition YhcS:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "new_value"))(panLang.Return(Const(n2w 0))).
Definition storage_upsert:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]YhcS.
End QbF9.

Module Qa6K.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import QbF9 QdF Qbs QM0 Q21 Qo2 Qbw.
Section Storage.
Context {F:Type}(root:prog 64)(start:state 64 F)(frame:heap_assertion)(payload:panSem.v 64).
Hypothesis Code:code start=Yi.
Hypothesis Shape:shape_of payload=Comb[One;One;One;One].
Definition Yhcp f:=List.In f[strlit "bal_ensure_account";strlit "htab_get";strlit "lst_new";strlit "htab_set"].
Hypothesis Writers:forall f(vs:list(panSem.v 64))b ls rt en u val,Yhcp f ->lookup_code Yi f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->forall a,cells frame a ->memory u a=memory en a.
Hypothesis Push:forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 40) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->YcEQ u v 40 frame rv.
Definition Yhcx p:=forall(s t:state 64 F)ret,reached root start p s ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.




Definition Ydbe p:=forall(s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
forall a,cells frame a ->memory t a=memory s a.
Lemma storage_call dst f args:Yhcp f ->Ydbe(Call(Some(local_destination dst,None))f args).
Proof.
intros Member s t At Run a O;destruct(YcW s t dst f args Run)as(b & ls & rt & val & u & Entry & E & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & Args & Look & Tick);rewrite(YN _ _ Code _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Writers _ _ _ _ _ _ _ _ Member Look Enter E a O)).
Qed.
Lemma storage_seq p q:Ydbe p ->Ydbe q ->Ydbe(Seq p q).
Proof.
intros P Q s t At Run a O;destruct(Ya3 _ _ _ _ Run)as(u & L & R).
rewrite(Q u t(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L))R a O).
exact(P s u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L a O).
Qed.


Lemma storage_before p q:falls_through p=true ->framed(strlit "new_value")p=true ->Ydbe p ->Yhcx q ->Yhcx(Seq p q).
Proof.
intros Fall Fr P Q s t ret At V Run a O;destruct(YaB _ _ _ _ _ Fall Run)as(u & One & Two).
rewrite(Q u t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ One)) (eq_trans(Ybl _ _ Fr _ _ _ One Logic.I)V)Two a O).
exact(P s u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))One a O).
Qed.


End Storage.
End Qa6K.

Module QarJ.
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
Local Abbreviation root:=YbG.





Definition YlUN(bs:word 64)(r:table_instance) (old:YxR):heap_assertion.
Proof.
set(read:=fun a=>exists base n,YD7 bs r base n /\YA base n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End QarJ.

Module QaGU.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Import QJ Qml.
Import finite_map.
Definition YalA i upper:exp 64:=Cmp Less(Var Local i) (Var Local upper).
Lemma Yfdn {F} (s:state 64 F)i upper x limit v :
Ya s i x -> Ya s upper limit -> eval s(YalA i upper)=Some(ValWord v) -> v<>n2w 0 ->
YfG x<YfG limit.
Proof.
intros X U;unfold YalA;cbn[eval];unfold Ya in X,U;rewrite X,U;cbn[ValWord word_cmp].
rewrite word_lt_Zs;destruct(Z.ltb_spec(Zs x) (Zs limit));intros[= <-]NZ;[|congruence].
pose proof(signed_index_Z x);pose proof(signed_index_Z limit);lia.
Qed.
Lemma YbQa limit :
YfG limit-YfG(n2w 0)<=w2n limit.
Proof.
pose proof(signed_index_Z limit)as L;change(YfG(n2w 0))with(INT_MIN 64).
unfold Zs in L;destruct(N.leb_spec(INT_MIN 64) (w2n limit));lia.
Qed.
Section Scan.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable i upper:panLang.varname.
Variable body:prog 64.
Let g:=YalA i upper.
Let loop:=While g body.
Variable price:N.
Variable ready:state 64 F->Prop.
Hypothesis tick_ready:forall st,ready st -> ready(dec_clock st).
Hypothesis repeat_ready:forall st u,mapped st -> ready st -> evaluate(body,dec_clock st)=(None,u) -> ready u.
Hypothesis advance:nested_stride i body=Some 1.
Hypothesis preserve:nested_stride upper body=Some 0.
Lemma YcAt(s t:state 64 F)x bound r k :
reached root start loop s -> mapped s -> ready s -> Ya s i x -> Ya s upper bound ->
(forall st v,reached root start body st -> mapped st -> ready st -> Ya st i v -> Ya st upper bound ->
YfG v<YfG bound -> forall result finish j,evaluate(body,st)=(result,finish) ->
result<>Some TimeOut -> source_work YI body st=Some j -> j<=price) ->
evaluate(loop,s)=(r,t) -> r<>Some TimeOut -> source_work YI loop s=Some k ->
k<=YI loop+(YI loop+price)*(YfG bound-YfG x).
Proof.
intros Reach M Initial Index Upper Pay E Good W.
set(inv:=fun st:state 64 F=>fun n:N=>exists v,Ya st i v /\ Ya st upper bound /\
reached root start loop st /\ mapped st /\ ready st /\ n=YfG bound-YfG v).
eapply(YnI YI g body inv price);[|exists x;exact(conj Index(conj Upper(conj Reach(conj M(conj Initial eq_refl)))))|exact E|exact Good|exact W].
intros st n v res u(idx & Idx & Up & Here & Map & Ready & ->)Test NZ Fuel Run OK.
pose proof(Yfdn _ _ _ _ _ _ Idx Up Test NZ)as Lt.
pose proof(YhS _ _ _ advance(dec_clock st)idx Idx)as Next.
pose proof(YhS _ _ _ preserve(dec_clock st)bound Up)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YfG(idx+n2w 1)%w=YfG idx+1).
{ apply(YTR _ 1(YfG bound));[exact Lt|].
assert(YfG bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
split.
- intros j J;exact(Pay(dec_clock st)idx(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ Test NZ ltac:(lia)))Map(tick_ready _ Ready)Idx Up Lt res u j Run OK J).
- destruct res as[res|];[destruct res|];try solve[lia|contradiction].
all:exists(YfG bound-YfG(idx+n2w 1)%w);split;[rewrite Step;lia|].
all:exists(idx+n2w 1)%w;split;[exact Next|];split;[exact Held|];split;
[eapply reached_child;[exact Here|eapply while_next_run;[exact Test|exact NZ|lia|exact Run|auto]]|
split;[exact(YP _ _ _ _ Run Map)|split;[exact(repeat_ready _ _ Map Ready Run)|reflexivity]]].
Qed.
End Scan.
End QaGU.

Module QpJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX QY.
Fixpoint declarations_for key(p:prog 64) : list(prog 64) :=
match p with Dec k _ _ b=>if decide(k=key)then p::declarations_for key b else declarations_for key b
| DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>declarations_for key b
| Seq a b|If _ a b=>declarations_for key a++declarations_for key b
| _=>[]end.
Definition YgD:=List.hd Skip(declarations_for(strlit "icap") (Yh guestFn_update_builder_from_tx)).
Definition Yi1:=match YgD with Dec _ _ _(Dec _ _ _(While _ b))=>b|_=>Skip end.
Definition Ylnu:=YalA(strlit "j") (strlit "icap").
Definition YatY:=While Ylnu Yi1.
Example storage_scan_shape:YgD=
Dec(strlit "icap")One(panLang.Load One(increment(strlit "inner") (n2w 24)))
(Dec(strlit "j")One(panLang.Const(n2w 0))YatY).
Proof. reflexivity. Qed.
Definition Ylnp:=Yl0 Ycg7 0 Yi1.
Import QaJz QJ.
Example storage_scan_checks:
(nested_stride(strlit "j")Yi1,nested_stride(strlit "icap")Yi1,
arena_check YR2 Yi1)=(Some 1,Some 0,true).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YaZ builder_table YR2 Yi1.




Definition YcCI n count:=
YI YgD+2+(YI YatY+(YI YatY+n)*count).
Lemma YYq {F} (s:state 64 F)name tab pos v:
Ya s name tab -> Yaj s tab 24 pos ->
eval s(panLang.Load One(increment name(n2w 24)))=Some v -> v=ValWord pos.
Proof.
intros Tab[_ Cell]E;cbn[eval]in E;rewrite(Ybc _ _ _(n2w 24)Tab)in E.
cbn[ValWord mem_load mem_load_f]in E;destruct(is_wf_shape _ _)in E;try discriminate E.
destruct(classical_dec _)in E;try discriminate E;unfold Yj in Cell;rewrite Cell in E;injection E;auto.
Qed.
Definition Y9R {F} (s:state 64 F)key limit :=
exists tab pos,Ya s key tab /\ Yaj s tab 24 pos /\ w2n pos<=limit.
End QpJ.

Module QhO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX.
Import QpJ QzL QJ QaJz QbcR.
Definition Ygbv:=39574808182400116173612634423837770635795690903279918597762178438791.
Definition Ygbw := YcCI Ygbv(YFm 32).
Definition Ygbt(p:prog 64) := match p with
| Dec key _ _ _=>if decide(key=strlit "icap")then Some Ygbw else None
| _=>None end.
Definition Y2A:=List.hd Skip(declarations_for(strlit "cap") (Yh guestFn_update_builder_from_tx)).
Definition Ydw:=match Y2A with Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YbX:=match Y2A with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YsH:=match YbX with Dec _ _ _ p=>p|_=>Skip end.
Definition YB6:=match YsH with Seq _(Seq _(Seq(While _ b)_))=>b|_=>Skip end.
Definition outer_guard:=YalA(strlit "i") (strlit "cap").
Definition Ygg5:=region_quote Ygbt(fun _ _=>None)Ycg7.
Definition Ye4N b:= (nested_stride(strlit "i")b,nested_stride(strlit "cap")b,arena_check YR2 b).
Example builder_outer_controls : (Ye4N Ydw,Ye4N YB6) =
((Some 1,Some 0,true),(Some 1,Some 0,true)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylu9 {F} (s:state 64 F)key size stride :=
exists tab keys nodes order pos cap,Ya s key tab /\ YdP s tab keys nodes order pos size stride cap.
Definition YeEB {F} root(start:state 64 F)p key size stride :=
forall st,reached root start p st -> mapped st -> Y7 st -> Ylu9 st key size stride.
Record builder_tables {F} root(start:state 64 F) : Prop := {
account_rows_layout:YeEB root start Y2A(strlit "aw")20 24;
outer_rows_layout:YeEB root start YsH(strlit "outer")20 24;
inner_rows_layout:YeEB root start YgD(strlit "inner")32 32 }.

Definition YaGi {F} root(start:state 64 F)p key limit :=
forall st,reached root start p st -> mapped st -> Y7 st -> Y9R st key limit.
Record builder_counts {F} root(start:state 64 F) : Prop := {
account_count_bound:YaGi root start Y2A(strlit "aw") (YFm 24);
outer_count_bound:YaGi root start YsH(strlit "outer") (YFm 24);
inner_count_bound:YaGi root start YgD(strlit "inner") (YFm 32) }.









Local Opaque Ydw YB6 region_quote Ygbt Ygbw.







Definition account_row_work:=4971464577897956904444706464591755261817862782776706785066877.
Definition YgwE:=138323887874342188455935734082553391652535524425380038758746851950376662625.
End QhO.

Module QJS.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX.
Import QpJ QzL QJ QaJz QbcR.
Import QhO QM9.
Definition YbLh row limit b :=YI(While outer_guard b)+(YI(While outer_guard b)+row)*limit.
Lemma YdVp {F} root(start s:state 64 F)b q pos row last limit :
Ye4N b=(Some 1,Some 0,true) ->
YCE(YPH root start)b row -> YCE(YPH root start)q last ->
reached root start(Seq(While outer_guard b)q)s -> mapped s -> Y7 s ->
Ya s(strlit "i") (n2w 0) -> Ya s(strlit "cap")pos -> w2n pos<=limit ->
YbV s(Seq(While outer_guard b)q) (1+(YbLh row limit b+last)).
Proof.
intros Check Body Tail R M A Zero Upper Fit.
set(loop:=While outer_guard b).
assert(S:arena_check YR2 b=true)by exact(f_equal snd Check).
pose proof(YvL _(@YaBI F)b S)as Effect.
apply Yze.
- intros r t k Run Good W;unfold YbLh.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(YbQa pos)Fit)].
eapply(@YcAt F root start(strlit "i") (strlit "cap")b row(@Y7 F)).
+ intros;assumption.
+ intros st u Map Ordered B;exact(Effect(dec_clock st)u None Map Ordered B I).
+ exact(f_equal(fun x=>fst(fst x))Check).
+ exact(f_equal(fun x=>snd(fst x))Check).
+ exact(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _)).
+ exact M.
+ exact A.
+ exact Zero.
+ exact Upper.
+ intros st v Rc Map Ordered _ _ _ r' t' j;exact(Body st r' t' j(conj Rc Ordered)Map).
+ exact Run.
+ exact Good.
+ exact W.
- intros u Run r t k;apply(Tail u r t k);[split|exact(YP _ _ _ _ Run M)].
+ exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run)).
+ exact(Yho0 _ _ Effect s u None M A Run I).
Qed.
Definition Yame:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition Yccx key:exp 64:=panLang.Load One(increment key(n2w 24)).
Definition Ya9q:prog 64:=Assign Local(strlit "cap") (Yccx(strlit "outer")).
Definition YaZh:prog 64:=Assign Local(strlit "i") (panLang.Const(n2w 0)).
Definition Yct8:=Seq(While outer_guard YB6)Yame.
Example prep_shape:YsH=Seq Ya9q(Seq YaZh Yct8).
Proof. reflexivity. Qed.
Definition Ylm7:=1+(YI Ya9q+
(1+(YI YaZh+(1+(YbLh YgwE(YFm 24)YB6+YI Yame))))).
Local Opaque Yi YR2 YB6 Ydw.
Local Opaque Ylnp Ygg5 Ygbv YgwE account_row_work.
Lemma YfxY {F} root(start:state 64 F):
YCE(YPH root start)Yame(YI Yame).
Proof. intros s r t k _ _ _ _ W;rewrite Ybn in W;cbn[Yame work_layer]in W;injection W as <-;reflexivity. Qed.
End QJS.

Module QagJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX.
Import QpJ QzL QJ QaJz QbcR.
Import QhO QM9.
Import QJS QW6.
Definition Yaof:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Example storage_tail_shape: YbX=Dec(strlit "outer")One Yaof YsH.
Proof. reflexivity. Qed.
Definition YlnJ:=YI YbX+Ylm7.


Definition YazB := Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While outer_guard Ydw)YbX).
Example account_scan_shape:Y2A=Dec(strlit "cap")One(Yccx(strlit "aw"))YazB.
Proof. reflexivity. Qed.


Local Opaque Ygg5 Ydw account_row_work region_quote YlnJ.


Definition YceG:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 16)]).
Definition Yamd:=Dec(strlit "aw")One YceG Y2A.
Definition Yro:=Yh guestFn_update_builder_from_tx.
Example builder_entry_shape:Yro=Dec(strlit "idx")One(Var Global(strlit "bal_index"))Yamd.
Proof. reflexivity. Qed.
End QagJ.

Module QZ2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qac.
Lemma Yiz7 {F}(s t:state 64 F)tx tab rv:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 32 tab ->
Yj s tab 24=Word(n2w 0) ->evaluate(YbX,s)=(Some(panSem.Return rv),t) ->
Yl t=Yl s.
Proof.
intros Ts Slot Count Run;rewrite storage_tail_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Prep & ->).
change(eval s(YaHb "ts" 32)=Some v)in Read;rewrite(YbGD s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-.
rewrite prep_shape in Prep.
destruct(YaB Ya9q _ _ _ _ eq_refl Prep)as(mid & AssignCap & Tail).
rewrite evaluate_eqn in AssignCap;cbn[Ya9q evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Yccx in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybc _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
destruct(YaB YaZh _ _ _ _ eq_refl Tail)as(last & Reset & Finish).
rewrite evaluate_eqn in Reset;cbn[YaZh evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate Reset].
unfold Yct8 in Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish;rewrite fix_clock_evaluate in Finish.
rewrite(evaluate_eqn(While _ _))in Finish;cbn[evaluate_body outer_guard QaGU.YalA eval set_var set_locals locals]in Finish;rewrite !FLOOKUP_UPDATE in Finish;cbn[negb]in Finish.
rewrite evaluate_eqn in Finish;injection Finish as _ <-;reflexivity.
Qed.
End QZ2.

Module Qbm6.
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
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Lemma YhpN {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaB(YC3 BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply(YzK u t _ _ _ _(Yjk _ _ _ _ End));exact(YbmF s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem YlM9 {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->withdrawal_tables last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(YbmF s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(YzK u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(YbmF m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm(YzK u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(YzK z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(YhpN en f bo arr idx w addr r Me(YzK z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(YzK last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit(YzK f before _ _ _ _ Exit Ft)End Time)).
Qed.
End Qbm6.

Module QsQ.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qjk Qym QgG QbR.
Theorem YDr input ctxt s0 k out p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out p u ->Ya12 u YaD 64.
Proof.
intros D start At Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBP input ctxt s0 k st D Reach)as(bs & ptr & B & P & Fit).
pose proof(Yn _ _ _ _ _ _ Sub Later)as Full;pose proof(YN _ _ C _ _ Reach)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End QsQ.

Module QbtS.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Theorem Ygxe input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account_optional)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YlM9 s t bo arr idx w addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
destruct(YDr input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof W as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
exact(Yde4 input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)W Order Nib Above U P End ltac:(lia)).
Qed.
End QbtS.

Module QBX.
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
Theorem YdeW {F}(start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
withdrawal_tables s bo arr idx w ->evaluate(YfY,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M Base Site St Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:Yf4 s).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(YfY,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(YcW s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(YapD(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other & Pn & Size & Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yah8 s t bo arr idx w hp next St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(Yavp s t hp Ms Hp Hi Run);lia.
Qed.
End QBX.

Module QKz.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QIJ Qa71 Qa6B Qae Qad QaC QaY.
Import QbbU QaGs QaB QZ Qp5 Q0c QLh QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ QdT Qaat.
Lemma YaDE {F}(s t:state 64 F)bo arr idx:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YHV s bo arr idx ->YHV t bo arr idx.
Proof.
intros W G D B(hp & buf & bs & tab & H & Sk & Lo & Gap & Fields & Rows).
exists hp,buf,bs,tab;split;[unfold Yo;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Lo|split;[exact Gap|split]]]].
- exact(YjXM s t bo _ _ G W D Fields).
- apply(YbUL s t hp bs tab _ Rows);try assumption;intros;now rewrite ?G,?W.
Qed.


Lemma YkI2 {F}(s t:state 64 F)bo arr idx rv:
mapped s ->YHV s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YHV t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp & buf & bs & tab & H & Sk & Lo & Gap & (B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows)Count Run.
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr(or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_ & I).
destruct(YeaR s t rv Run)as(len & Len).
destruct(YgWu s t hp bo arr idx bs tab(YJu buf bo arr)len rv M H Hi Len B A I ltac:(lia)Fit Count
(or_intror(or_introl(conj eq_refl eq_refl))) (or_intror(or_intror(conj eq_refl eq_refl)))Rows Run)as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,buf,bs,tab;split;[exact Hp|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Lo|split;[exact Gap|split;[|exact Kept]]]]].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.
End QKz.

Module QcEF.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QfZ Qbs QaM QaB QQ Qag Qah.
Definition Yck5 k(off:N):exp 64:=if off=?0 then Var Local(strlit k)else Op Add[Var Local(strlit k);Const(n2w off)].
Definition YenO:list(N*N*N):=[(0,192,48);(48,288,32);(80,352,8);(88,416,96);(184,544,8)].
Definition YfG6(chunk:N*N*N):prog 64:=let '(dst,src,len):=chunk in
copy_call(Yck5 "out" dst)(Yck5 "data" src)(Const(n2w len)).
Definition Ydrt chunks:prog 64:=List.fold_right(fun c q=>Seq(YfG6 c)q)(panLang.Return(Const(n2w 0)))chunks.
Lemma YiDJ {F}(s:state 64 F)k off base:
Ya s(strlit k)base ->eval s(Yck5 k off)=Some(ValWord(base+n2w off)%w).
Proof.
intros V;unfold Yck5;destruct(off=?0)eqn:E.
- apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact V.
- cbn[eval extra.OPT_MMAP];unfold Ya in V;rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YiqN {F} chunks(s t:state 64 F)out rv:
Forall(fun c:N*N*N=>fst(fst c)<192 /\fst(fst c)+snd c<=192)chunks ->
code s=Yi ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(Ydrt chunks,s)=(Some(panSem.Return rv),t) ->YdA s t(w2n out)192.
Proof.
intros Valid;revert s;induction Valid as[|[[dst src]len]more Fits All IH];intros s C Out Room Run.
- change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _ <-;unfold YdA;intros;reflexivity.
- cbn[fst snd]in Fits.
destruct(YaB(YfG6(dst,src,len))(Ydrt more)s t rv eq_refl Run)as(u & Copy & Tail).
assert(Off:w2n(out+n2w dst)%w=w2n out+dst).
{ apply Yq;lia. }
destruct(QfZ.copy_call_range s u(Yck5 "out" dst)(Yck5 "data" src)(Const(n2w len))_ len C(YiDJ s "out" dst out Out)eq_refl
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Off;lia)Copy)as(L & Write).
pose proof(IH u(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)ltac:(unfold Ya;rewrite L;exact Out)Room Tail)as Rest.
intros a Away;rewrite Rest by exact Away;apply Write;rewrite Off;destruct Away;[left|right];lia.
Qed.
End QcEF.

Module Qb2A.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 QY.
Import QcEF Qdl Qik Qbe Qag QaP Qak QKy QJ Qaf Qgh Qat Qbd Qad Qae QaB Qac.
Definition deposit_effect {F}(s t:state 64 F)(out:word 64):=globals t=globals s /\YdA s t(w2n out)192.
Definition YbdR(p:prog 64):=forall F(s t:state 64 F)hp out rv,code s=Yi ->Yo s hp ->
Ya s(strlit "mark")hp ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Lemma YcN2 {F}(s t u z:state 64 F)out:
Yx u=Yx s ->Yx t=Yx z ->deposit_effect u z out ->deposit_effect s t out.
Proof. intros A B(G & W);injection A as Mu Gu;injection B as Mt Gt;split;[congruence|intros a L;rewrite Mt,<-Mu;exact(W a L)]. Qed.
Lemma Yira p q:arithmetic_read_only(arithmetic_reader 8)p=true ->
framed(strlit "mark")p=true ->framed(strlit "out")p=true ->YbdR q ->YbdR(Seq p q).
Proof.
intros Read Mark Output Tail F s t hp out rv C H K O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:Left;pose proof(Ydf _(YbP 8)p Read s u _ C Left)as Data.
- injection Run as -> <-;injection Data as Mu Gu;split;[exact Gu|intros a _;rewrite Mu;reflexivity].
- apply(YcN2 s t u t out Data eq_refl);apply(Tail F u t hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Left)C)).
+ unfold Yo;rewrite(f_equal snd Data:globals u=globals s);exact H.
+ unfold Ya;rewrite(Ybl _ _ Mark _ _ _ Left Logic.I);exact K.
+ unfold Ya;rewrite(Ybl _ _ Output _ _ _ Left Logic.I);exact O.
+ exact Room.
+ exact Run.
Qed.
Lemma Yiq8 key sh e q:key<>strlit "mark" ->key<>strlit "out" ->YbdR q ->YbdR(Dec key sh e q).
Proof.
intros X Y Tail F s t hp out rv C H K O Room Run.
destruct(Yc6v _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v & last & At & Body & Close).
apply(YcN2 s t(set_var key v s)last out eq_refl(f_equal(@Yx F)Close)).
apply(Tail F(set_var key v s)last hp out rv C H);try assumption;unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yiq7 key sh f args q:key<>strlit "mark" ->key<>strlit "out" ->arithmetic_reader 8 f=true ->
YbdR q ->YbdR(DecCall key sh f args q).
Proof.
intros X Y Allowed Tail F s t hp out rv C H K O Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Call & Body & ->).
rewrite C in Look;pose proof(YbP 8 f Allowed vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Call)as Data.
set(mid:=set_var key v(set_locals(locals s)z))in *.
assert(M:Yx mid=Yx s)by exact Data.
apply(YcN2 s _ mid last out M eq_refl).
apply(Tail F mid last hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)).
- unfold Yo;rewrite(f_equal snd M:globals mid=globals s);exact H.
- unfold mid,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold mid,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact Room.
- exact Body.
Qed.
End Qb2A.

Module Qby5.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa71 Qa6B Qae Qad QaY.
Import QbbU QaGs Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Import Qasf QIJ QfZ Qbd QaC QaB Qik QnG Qbs.

Import Qb2A.
Import Qvy QaP Qgh QIJ QaC Qasf Qbd Qaf Qaa.
Import Qac QG Qdf Qav QaW Qbv Qbe Qag QKz QnZ.
Section ReturningOutput.
Context {F}(start:state 64 F) (lower:N)(bo arr idx:word 64).
Local Abbreviation root:=QG.entry_call.
Local Abbreviation output s:=(YHV s bo arr idx).














End ReturningOutput.
End Qby5.

Module QbCF.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Theorem Ygxb input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(Ygxe input ctxt s0 k out en z bo arr idx w addr lower v D Out Here(YzK s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(YzK z b _ _ _ _ eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
apply(YzK mid t _ _ _ _(eq_trans Exit(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached Yaq out YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
exact(YdeW start b mid bo arr idx w M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Out E)B Call).
Qed.
End QbCF.

Module Qby6.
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
Lemma YhpL {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_tables s bo arr idx w ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Run;pose proof(YQn s t ret M(YbSF _ _ _ _ _ S)Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(Y9B bo arr idx w s t Mem Gl D B S).
Qed.
Lemma YlNB {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaB(Yyz(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(YaEY s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YzK fin u _ _ _ _ Exit(YhpL en fin bo arr idx w v Me(YzK s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Clear);exact A).
destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z & SetIt & End).
apply(YzK z t _ _ _ _(Yjk _ _ _ _ End));exact(YdWu u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YP _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem YlNx {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(YdWu s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YP _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Y9B bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_tables last bo arr idx w);apply(YzK z last _ _ _ _(Yjk _ _ _ _ End)).
destruct(YpI _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(YaEY b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(YzK fin z _ _ _ _ Exit(YlNB en fin bo arr idx w addr v0 Me(YzK b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End Qby6.

Module QbCG.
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
Import Qak QN QT QU QaB QQ Qat QZ Qad Qae QaC Qab Qasf Qbs Qav4 Qe4 Qac Qbe Q8d QnZ QKz Qby5 QJ Qaf QG Qam.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QaHS.
Lemma YfGR {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YW4,s)=(None,t) ->
Ya t(strlit "a")hp /\w2n hp+56<=w2n(Yaa hp(n2w 56))<=w2n Yy /\YbdQ s t hp(Yaa hp(n2w 56)).
Proof. exact(YaVz s t hp). Qed.
End QbCG.

Module QbSm.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Theorem YjYz input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Yab7,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yab7 b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(Ygxb input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YzK s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(YzK z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & Ya2q & read_arrays & write_arrays & H & Al & Hi & _).
destruct(YaB YW4 YUa b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YfGR b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached Yaq out YUa u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(YQ1 _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywb st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached Yaq out Ywb mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(YbpA st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yaa hp(n2w 56)));lia)StoreRun)as(Gm & Keep).
assert(Fm:YbdQ b mid hp(Yaa hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(Yah8 b mid bo arr idx w hp(Yaa hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yv2 List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(YcW b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybi _ _ _ _ StoreRun))as Lmid.
destruct(YaB(Yyz(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Y9z mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact(YzK f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(Yjk _ _ _ _ R)Exit)))(YlNx en f bo arr idx w addr hp v Me(YzK mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End QbSm.

Module Qbeo.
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
Import Qafr Qil QaY.
Lemma YlNb {F}(s t:state 64 F)bo arr idx w:
withdrawal_tables s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof S as(hp & a & d & e & H & Al & Hi & _).
apply(Yah8 s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[Yv2 List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Lemma Yb4y {F} root(start s t:state 64 F)key sh f args q:
code s=Yi ->arithmetic_reader 8 f=true ->reached root start(DecCall key sh f args q)s ->
evaluate(DecCall key sh f args q,s)=(None,t) ->exists v en last,reached root start q en /\locals en=locals(set_var key v s) /\
evaluate(q,en)=(None,last) /\memory en=memory s /\globals en=globals s /\memaddrs en=memaddrs s /\be en=be s /\Yl t=Yl last /\clock t=clock last.
Proof.
intros C Read Site Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Nz;[discriminate Run|apply N.eqb_neq in Nz];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Get;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[apply andb_true_iff in Sh as[Sh Rt];apply bool_decide_spec in Sh,Rt|discriminate Run].
set(en:=set_var key v(set_locals(locals s)mid))in *;destruct(evaluate(q,en))as[r last]eqn:Tail;injection Run as -> <-.
exists v,en,last;split;[eapply reached_child;[exact Site|eapply continuation_run;[exists vs;exact(conj A(conj L Nz))|exact Get|exact Sh|exact Rt]]|].
split;[reflexivity|split;[exact Tail|]].
rewrite C in L;pose proof(YbP 8 f Read vs pc ls rt L(set_locals ls(dec_clock s))mid _ C Get)as Data.
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & B & _).
injection Data as Mem G;exact(conj Mem(conj G(conj D(conj B(conj eq_refl eq_refl))))).
Qed.
End Qbeo.

Module QbSn.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import Qc0 QbSm Qg1 Qabq Qak QaM.
Import alist.
Definition withdrawal_row_address rows j:=(Ygh rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input(rows bs:word 64)j count:
sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->
sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,Ygh;rewrite Yq by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=Yyz(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Theorem Yhw2 input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygh rows(n2w j)44) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybc s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yyz;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(YkY _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(withdrawal_tables z bo arr idx w);exact(YjYz input ctxt s0 k out en z bo arr idx w addr lower v D Out Path(YzK s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
End QbSn.

Module QZM.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import Qc0 QbSm Qg1 Qabq Qak QaM.
Import alist.
Import Qbeo QbSn Qil QaY Qd3.
Definition withdrawal_iteration:=match Yh guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
Theorem YlNW input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YxH _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yud s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(YxH _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?YM0)=_=>set(b:=YM0)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Yb4y _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(Ya3 _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:Ya en(strlit "w")(Ygh rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w b en Mem G Dom Byte(YzK s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yhw2 input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(YlNb mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply(YzK last _ _ _ _ _ Exit);exact(YzK after last _ _ _ _ F Cl).
Qed.
End QZM.

Module QqA.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qjk Qym QgG QbR.
Import Qzu QCp QaD Qck.
Theorem YuZ input ctxt s0 k out p s bs buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out p s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)sk_key=Some(ValWord buf) ->w2n bs+168<=w2n buf.
Proof.
intros D start At Later B K;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & Mark & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _ C Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YIw input ctxt s0 k st D Reach)as(key & Sk & owner & tab & Bs & Slot & Low & Gap & Fit & Empty).
pose proof(Yn _ _ _ _ _ _ Sub Later)as Full;pose proof(YN _ _ C _ _ Reach)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & All & _).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),Bs in B;injection B as <-.
rewrite(proj2(Yam _ _ All _ _ _ _ Cs Stable Full)),Sk in K;injection K as <-;lia.
Qed.
Corollary YbBc input ctxt s0 k out p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo.
Proof.
intros D start At Later(hp & a & d & e & H & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & _).
pose proof(YuZ input ctxt s0 k out p s _ _ D At Later Bs Sk);lia.
Qed.
End QqA.

Module Qchp.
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
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import QaEw.
Theorem YlOy {F}(s t:state 64 F)bo arr idx w dest key val ret b n cell:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YVn w bo arr b n ->YA b n cell ->memory t cell=memory s cell.
Proof.
intros M State Select Low High T K V Run Owned Inside.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In(YlX dest arrays)(Yain w a d e)).
{ destruct Select as[->|[->| ->]];[exists a|exists d|exists e];cbn[Yain List.In];auto. }
destruct Sel as(arrays & In);set(tab:=YlX dest arrays)in *.
assert(G:YdC s hp(YVn w bo arr)[tab])by(eapply YahB;[intros q[<-|[]];exact In|exact Gr]).
pose proof(YcFG s bo arr idx w hp State Hp)as Bounds.
destruct(Ybga s t hp(YVn w bo arr)tab[]key val ret G ltac:(intros q[])Bounds
ltac:(intros x Read;destruct(YdeX w bo arr key Low High x Read)as(ptr & len & O & C);exists ptr,len;split;[left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia)Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
exact(Frame b n cell(or_introl Owned)Inside).
Qed.
Corollary Yhp6 {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Dest Low High T K V Run Base End.
apply(YlOy s t bo arr idx w dest key val ret(n2w sourceBase)(w2n(w_bs w)-sourceBase)cell M W Dest Low High T K V Run).
- unfold YVn,YaLP;auto 8.
- unfold YA;change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Import Qx8 Qav.
Lemma YlOt {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
f<>TransactionWrite ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(Yhp6 en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qchp.

Module Qdog.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbT QQ QN QT QU Qad Qbx Qae Qar Qaq Qa4 QaL.
Open Scope N_scope.
Theorem Yk8b {F}(s t:state 64 F)hp r key value ret:
Yay s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
112<=w2n key ->w2n key+Yas r+7<=w2n(Yv r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,88<=w2n cell ->w2n cell+8<=w2n(Yv r) ->memory t cell=memory s cell.
Proof.
intros Ready H Al Lim Low High M T K V Run.
set(tab:=Yv r)in *.
set(prefix:=fun(b:word 64)(n:N)=>b=n2w 88 /\n=w2n tab-88).
assert(Base:w2n(n2w 88:word 64)=88)by reflexivity.
assert(End:w2n tab+88<=w2n hp)by(exact(proj2(Yc1 s hp r tab 88 Ready(or_introl(conj eq_refl eq_refl))))).
assert(G:YdC s hp prefix[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]]Ne;contradiction].
intros b n c k(-> & ->)Seg;left;destruct(Yc1 s hp r c k Ready Seg);unfold tab in *;lia. }
destruct(Ybga s t hp prefix r[]key value ret G ltac:(intros q[])
ltac:(intros b n(-> & ->);lia)
ltac:(intros cell(j & Bound & ->);exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|];
unfold YA;rewrite(Ynn key(Yas r)j)by(pose proof(w2n_lt tab);lia);lia)
ltac:(pose proof(w2n_lt tab);lia)H Al Lim M T K V Run)as(stop & updated & _ & _ & _ & _ & Keep).
intros cell L R;apply(Keep(n2w 88)(w2n tab-88)cell);[left;split;reflexivity|unfold YA;lia].
Qed.
End Qdog.

Module QcWU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb9g QaAg QfS QCp Qbx QaDi Qck QaD Qab Qie QJ Qac QQ QG Qad Qae QcV Qar Qaq QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdog Qbx Qge QaEw.
Theorem Yhp7 {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n cell ->w2n cell+8<=w2n dest ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Floor End.
destruct State as(hp & a & d & e & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & First & Second & Rd & Wr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In(YlX dest arrays)(Yain w a d e)).
{ destruct Dest as[->|[->| ->]];[exists a|exists d|exists e];cbn[Yain List.In];auto. }
destruct Sel as(arrays & In).
pose proof(proj1(proj1 Gr _ In))as Ready.
apply(Yk8b s t hp(YlX dest arrays)key val ret Ready H Al Cap);try assumption.
- unfold sourceBase in Low;lia.
- change(w2n key+20+7<=w2n dest);destruct Dest as[->|[->| ->]];lia.
Qed.
Theorem YlOE {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)+YH<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Start End.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & Blo & Log & Past & Gap & Fit & _ & _ & _ & Rd & Wr & Sg & Top & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;repeat destruct Mem as[<-|Mem];try contradiction;rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as W.
change(memory(Yl t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell).
rewrite(Yhp7 en fin bo arr idx w dest key val rv cell(path_mapped _ _ _ _ M Site)
W(or_intror Dest)Low High Te Ke Ve Call ltac:(lia)ltac:(destruct Dest as[->| ->];lia)).
apply Write;lia.
Qed.
Import extra.
Import panLang.
Import QaB QQf Qx8 Qav Qak QY Qgh QaMM Qbs.
Lemma YlNd {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->w2n(w_log w)+YH<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run After Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(YlOE en z bo arr idx w _ addr val rv cell M S(or_intror eq_refl)Lo End eq_refl eq_refl eq_refl Body After Before).
Qed.
Lemma Yk76 {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)+YH<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(YaB(YC3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u & Call & End).
change(memory(Yl t)cell=memory s cell);rewrite(Yjk _ _ _ _ End);exact(YlNd s u bo arr idx w(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val cell M W Lo Hi A V Call After Before).
Qed.
Lemma Yk74 {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yyz(strlit "set_account")[e1;e2],s)=(None,t) ->w2n(w_log w)+YH<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(Y9z s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Yk76 en fin bo arr idx w addr val rv cell Me(YzK s en _ _ _ _ Entry W)Lo Hi K Va E After Before).
Qed.
End QcWU.

Module QcWV.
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
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import QaEw.
Import QcWU Qx8 Qav.
Lemma Yhp2 {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
f<>TransactionWrite ->88<=w2n cell ->w2n cell+8<=w2n(YIb w f) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(Yhp7 en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End QcWV.

Module QcrS.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QcWV Qb9g Qchp QaEw QfS QCp Qbx QaDi Qck QaD QQ QG Qad Qae QcV Qar Qaq QU QN QT Qa4 QaL QbT.
Open Scope N_scope.
Definition YdeS {F}(s:state 64 F)w(bo:word 64):=forall hp arrays,
Yo s hp ->Yay s hp(YlX(w_bt w)arrays) ->
forall b len,YV(YlX(w_bt w)arrays)b len ->
w2n b+len<=w2n(w_log w) \/w2n bo<=w2n b.
Theorem YlNo {F}(s t:state 64 F)bo arr idx w key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->YdeS s w bo ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")(w_bt w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Gap Low Bound T K V Run Before After.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & Buf & Log & Past & Out & Tx & _ & _ & _ & Rd & Wr & Stor & Top & _ & _ & _ & _ & _ & _ & _ & Gr).
set(r:=YlX(w_bt w)a).
assert(Member:List.In r(Yain w a d e))by(left;reflexivity).
pose proof(proj1 Gr r Member)as(Ready & Old).
set(region:=fun(b:word 64)(n:N)=>YVn w bo arr b n \/(b=w_log w /\n=w2n bo-w2n(w_log w))).
assert(G:YdC s hp region[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]]Ne;contradiction].
intros b n c k[O|(-> & ->)]S;[exact(Old b n c k O S)|].
destruct(Gap hp a Hp Ready c k S);unfold YS;lia. }
pose proof(YcFG s bo arr idx w hp State Hp)as Bounds.
destruct(Ybga s t hp region r[]key val ret G ltac:(intros q[])
ltac:(intros b n[O|(-> & ->)];[exact(Bounds b n O)|change YH with 16777216 in Past;lia])
ltac:(intros x Read;destruct(YdeX w bo arr key Low Bound x Read)as(b & n & O & C);
exists b,n;split;[left;left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia)Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
apply(Frame(w_log w)(w2n bo-w2n(w_log w))cell);[left;right;auto|unfold YA;lia].
Qed.
Import extra.
Import panLang.
Import Qx8 Qav QaMM Qgh QY Qbs Qak QaB.
Lemma YlNn {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=BlockRead in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
YdeS s w bo ->w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Gap Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(YlNo en z bo arr idx w addr val rv cell M S Gap Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End QcrS.

Module QcWW.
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
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qchp Qbm6.
Import QcWV QcrS.
Theorem Yhp1 {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
88<=w2n cell ->w2n cell+8<=w2n(w_rd w) ->
(forall en f r,reached opt s(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
Ya en(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return r),f) ->
memory f cell=memory en cell) ->

(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before BlockMark Witness Run.
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(Yhp2 s u bo arr idx w TransactionRead keyexp one addr(n2w 1)cell M W Lo Hi A eq_refl Mark ltac:(discriminate)Base Before)as Keep.
rewrite <-Keep;pose proof(YbmF s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- change(memory(Yl t)cell=memory(Yl u)cell);rewrite Frame;reflexivity.
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(YzK u m _ _ _ _ Frame U)as Wm.
pose proof(Yhp2 m z bo arr idx w TransactionRead keyexp one addr(n2w 1)cell Mm Wm Lo Hi Key eq_refl Again ltac:(discriminate)Base Before)as KeepZ.
pose proof(YbmF m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm Wm Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
change(memory(Yl t)cell=memory(Yl u)cell);rewrite Final,<-Frame;change(memory fin cell=memory m cell);rewrite <-KeepZ.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ change(memory(Yl fin)cell=memory(Yl z)cell);rewrite Same;reflexivity.
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(YzK z en _ _ _ _ Entry Zt)as We.
pose proof(YhpN en f bo arr idx w addr r Me We Lo Hi Ae Record)as Ft.
pose proof(BlockMark en f r Site We Ae Record)as Marked.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
pose proof(Witness before last v Visit(YzK f before _ _ _ _ Exit Ft)End Time)as WLast.
change(memory(Yl fin)cell=memory(Yl z)cell);rewrite Last,<-Entry;change(memory last cell=memory en cell);rewrite WLast.
change(memory(Yl before)cell=memory en cell);rewrite Exit;exact Marked.
Qed.

Import SourceSemantics.
Import Qau QfW QfN QhV Qaj Qcs.
Local Opaque guestAst Yi.
Theorem Yjen input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bo ->w2n(w_log w)<=w2n cell ->
(forall en,reached opt s(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
YdeS en w bo) ->

FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Log Gaps Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OutputTop & ArrayTop & _ & _ & _ & ReadTop & _).
apply(Yhp1 s t bo arr idx w addr cell rv Ms W Lo Hi Key);
[change(w2n YF)with 2701132496 in Front;lia|lia| | |exact Run].
{ intros en f r Site Tables Addr Record.
destruct(YaB(YC3 BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(Yl f)cell=memory en cell);rewrite(Yjk _ _ _ _ Done).
exact(YlNn en marked bo arr idx w keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ Ms Site)Tables Lo Hi Addr eq_refl SetIt(Gaps en Site Tables)Log Before). }
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)YaD=Some(ValWord nib))by(rewrite(proj2(Yam _ _(proj1 nibble_key_checked)opt s after_block_read en(proj1 Ms)ltac:(vm_compute;reflexivity)Visit));exact Nib).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
exact(YjH en last cell v(YN _ _(proj1 M)_ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia)Ne Below Front U P End ltac:(lia))End).
Qed.
End QcWW.

Module QcWX.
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
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qchp Qbm6.
Import QcWW.
Theorem YlOi {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before Witness Run.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Top & Rd & _).
apply(Yhp1 s t bo arr idx w addr cell rv M W Lo Hi A);
[change sourceBase with 2701131776 in Base;lia|lia| |exact Witness|exact Run].
intros en f r Site Tables Addr Record.
destruct(YaB(YC3 BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(Yl f)cell=memory en cell);rewrite(Yjk _ _ _ _ Done).
exact(YlOt en marked bo arr idx w BlockRead keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ M Site)Tables Lo Hi Addr eq_refl SetIt ltac:(discriminate)Base Before).
Qed.
Import SourceSemantics.
Import Qau QfW QfN QhV Qaj Qcs.
Local Opaque guestAst Yi.
Theorem Yjeo input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(YlOi s t bo arr idx w addr cell rv Ms W Lo Hi Key);[change sourceBase with 2701131776;change(w2n YF)with 2701132496 in Front;lia|exact Before| |exact Run].
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)YaD=Some(ValWord nib))by(rewrite(proj2(Yam _ _(proj1 nibble_key_checked)opt s after_block_read en(proj1 Ms)ltac:(vm_compute;reflexivity)Visit));exact Nib).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
exact(YjH en last cell v(YN _ _(proj1 M)_ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia)Ne Below Front U P End ltac:(lia))End).
Qed.
End QcWX.

Module QcWY.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import QcWX.
Theorem Ygxc input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(w2n cell+8<=w2n bo \/w2n cell+8<=w2n(w_bs w)) ->
(forall en z val,reached Yaq out(Yh guestFn_get_account_optional)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->Ya en(strlit "addr")addr ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return val),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time Upper Optional.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(Ygxe input ctxt s0 k out en z bo arr idx w addr lower v D Out Here(YzK s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Word:memory z cell=memory en cell).
{ apply(Optional en z v Here eq_refl(YzK s en _ _ _ _ eq_refl W)eq_refl Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(YzK z b _ _ _ _ eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
change(memory(Yl t)cell=memory s cell);rewrite Exit,(Yjk _ _ _ _ End);change(memory mid cell=memory en cell);rewrite <-Word;change(memory mid cell=memory b cell).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|reflexivity].
pose proof B as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
apply(Yavp b mid hp(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Next))H Limit Call);destruct Upper;lia.
Qed.
End QcWY.

Module QcEG.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import QcWX.
Import QcWY.
Theorem YjYy input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Time Front Before Nib Below.
apply(Ygxc input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Time(or_intror Before)).
intros en z val Here Same Tables Key Get Cut.
apply(Yjeo input ctxt s0 k en z bo arr idx w addr cell nib val lower D
(Yn _ _ _ _ _ _ Out Here)Tables Lo Hi Key Front Before);try assumption.
now rewrite Same.
Qed.
End QcEG.

Module Qdoh.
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
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import Qchp.
Theorem YlN4 {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M State Dest Lo Bound T K V Run Base Before Journal.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yhp6 en fin bo arr idx w dest key val rv cell(path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call Base Before)as Out.
change(memory(Yl t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell);rewrite Out.
pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-;apply Write;lia.
Qed.
Import Qgh QQf Qx8 Qav Qak QY.
Lemma YlNi {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Base Before Journal;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);exact(YlN4 en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before Journal).
Qed.
Lemma Yk77 {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(YaB(YC3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u & Call & End).
change(memory(Yl t)cell=memory s cell);rewrite(Yjk _ _ _ _ End);exact(YlNi s u bo arr idx w(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val cell M W Lo Hi A V Call Base Before Journal).
Qed.
Lemma Yk75 {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yyz(strlit "set_account")[e1;e2],s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(Y9z s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Yk77 en fin bo arr idx w addr val rv cell Me(YzK s en _ _ _ _ Entry W)Lo Hi K Va E Base Before Journal).
Qed.
End Qdoh.

Module QcEH.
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
Import Qby6 Qdoh.
Import QcWU.
Definition Yd5B w(bo cell:word 64):=
(sourceBase<=w2n cell /\w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n(w_log w)+YH<=w2n cell /\w2n cell+8<=w2n bo).
Lemma Yg4M {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yyz(strlit "set_account")[e1;e2],s)=(None,t) ->
Yd5B w bo cell ->memory t cell=memory s cell.
Proof.
intros M W Low Bound Arg Value Run[(L & B & J)|(L & B)].
- exact(Yk75 s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B J).
- exact(Yk74 s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B).
Qed.
Lemma YlND {F}(s t:state 64 F)bo arr idx w addr ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->Yd5B w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A Run Window.
destruct(YaB(Yyz(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(YaEY s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YzK fin u _ _ _ _ Exit(YhpL en fin bo arr idx w v Me(YzK s en _ _ _ _ Entry S)E))as U.
pose proof(YQn en fin v Me(YbSF _ _ _ _ _(YzK s en _ _ _ _ Entry S))E)as Data;injection Data as Mem _.
assert(C:memory u cell=memory s cell)by(change(memory(Yl u)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(f_equal(fun m=>m cell)Mem)).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Clear);exact A).
destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z & SetIt & End).
rewrite <-C;change(memory(Yl t)cell=memory u cell);rewrite(Yjk _ _ _ _ End);exact(Yg4M u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1))cell(YP _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt Window).
Qed.
Theorem YlNy {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Yd5B w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A V Run Window;destruct(YaB(Yyz(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(YdWu s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(Yg4M s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))cell M S Lo Hi A V Write Window)as Word.
pose proof(YP _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Y9B bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q b last ret eq_refl Tail)as(z & Test & End)end.
change(memory(Yl last)cell=memory s cell);rewrite(Yjk _ _ _ _ End),<-Word.
assert(Bword:memory b cell=memory u cell)by(change(memory mid cell=memory u cell);exact(f_equal(fun m=>m cell)Mem)).
rewrite <-Bword;change(memory z cell=memory b cell).
destruct(YpI _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|reflexivity].
destruct(YaEY b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
change(memory(Yl z)cell=memory(Yl b)cell);rewrite Exit,<-Entry;exact(YlND en fin bo arr idx w addr v0 cell Me(YzK b en _ _ _ _ Entry Up)Lo Hi Addr E Window).
Qed.
End QcEH.

Module QcWZ.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import QcEG QcEH.
Theorem Ygxd input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->Yd5B w bo cell ->
(forall en z ret,reached Yaq out(Yh guestFn_get_account)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->Ya en(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Before Window Getter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Yab7,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yab7 b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(Ygxb input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YzK s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
assert(Wz:memory z cell=memory s cell).
{ apply(Getter _ z ret Enter eq_refl(YzK s _ _ _ _ _ eq_refl Input)eq_refl Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(YzK z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & Ya2q & read_arrays & write_arrays & H & Al & Hi & _).
destruct(YaB YW4 YUa b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YfGR b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached Yaq out YUa u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(YQ1 _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywb st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached Yaq out Ywb mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(YbpA st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yaa hp(n2w 56)));lia)StoreRun)as(Gm & Keep).
assert(Fm:YbdQ b mid hp(Yaa hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(Yah8 b mid bo arr idx w hp(Yaa hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yv2 List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x OldBound _;exact(Old x OldBound). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(YcW b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybi _ _ _ _ StoreRun))as Lmid.
destruct(YaB(Yyz(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Y9z mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
assert(Bhp:w2n cell+8<=w2n hp).
{ pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & Gap0 & Fit0 & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-;lia. }
pose proof(proj2 Fm cell Bhp)as Wmid.
change(memory(Yl t)cell=memory s cell);rewrite End,Finish,(Yjk _ _ _ _ R),Exit.
change(memory f cell=memory s cell);rewrite <-Wz.
change(memory f cell=memory b cell);rewrite <-Wmid.
change(memory f cell=memory(Yl mid)cell);rewrite <-Entry.
exact(YlNy en f bo arr idx w addr hp v cell Me(YzK mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev Window).
Qed.
End QcWZ.

Module Qdoi.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import QcEG.
Import QcWZ QcEH.
Theorem YjYB input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Front Before Journal Nib Below.
apply(Ygxd input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site Input Order Lo HiKey Akey U P Run Cut ltac:(lia)).
- left;split;[|exact(conj Before Journal)].
change(w2n YF)with 2701132496 in Front;change sourceBase with 2701131776;lia.
- intros en z ret Enter Name Tables Addr Look Time.
apply(YjYy input ctxt s0 k out en z bo arr idx w addr cell nib lower ret D Out Enter Tables Order Lo HiKey Addr U P Look Time);try assumption.
now rewrite Name.
Qed.
End Qdoi.

Module Qdoj.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import QcEG QcEH.
Import QcWZ QcWY QcWW QcrS.
Theorem YlNz input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->
w2n(w_log w)+YH<=w2n cell ->w2n YF<=w2n cell ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
(forall en,reached Yaq out(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
YdeS en w bo) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Cut End Log Front Nib Below Gaps.
apply(Ygxd input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Cut End(or_intror(conj Log End))).
intros getter z ret Here Same Tables Key Get Time.
apply(Ygxc input ctxt s0 k out getter z bo arr idx w addr cell lower ret D Out Here Tables Order Lo Hi Key U P Get Time(or_introl End)).
intros en fin value At Ge Te Ae Read Tfin.
apply(Yjen input ctxt s0 k en fin bo arr idx w addr cell nib value lower D
(Yn _ _ _ _ _ _ Out At)Te Lo Hi Ae Front End ltac:(lia));try assumption.
- intros x Visit Wx;exact(Gaps x(Yn _ _ _ _ _ _ At Visit)Wx).
- now rewrite Ge,Same.
Qed.
End Qdoj.

Module QcW0.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import Qc0 QbSm Qg1 Qabq Qak QaM.
Import alist.
Import Qdoi QbSn.
Import Qdoj QcrS.
Definition Yfjr {F}(out:state 64 F)bo arr idx w(cell:word 64):=
(w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n cell+8<=w2n bo /\w2n(w_log w)+YH<=w2n cell /\
forall en,reached Yaq out(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
YdeS en w bo).
Theorem Yhw3 input ctxt s0 k out s t bo arr idx w rows j count lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygh rows(n2w j)44) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->w2n YF<=w2n cell ->Yfjr out bo arr idx w cell ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time Front Window Nib Below.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybc s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yyz;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(YkY _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(memory z cell=memory en cell);destruct Window as[(Before & Journal)|(EndCell & Log & Gaps)].
- exact(YjYB input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(YzK s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time Front Before Journal Nib Below).
- exact(YlNz input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(YzK s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time EndCell Log Front Nib Below Gaps).
Qed.

Import Qbeo QbSn Qil QaY Qd3.
Import QZM.
Theorem YlNX input ctxt s0 k out s t bo arr idx w rows j n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->w2n YF<=w2n cell ->Yfjr out bo arr idx w cell ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time Front Window Nib Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YxH _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yud s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(YxH _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?YM0)=_=>set(b:=YM0)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Yb4y _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(Ya3 _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:Ya en(strlit "w")(Ygh rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w b en Mem G Dom Byte(YzK s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(Ne:FLOOKUP(globals en)YaD=Some(ValWord nib))by(rewrite G;exact Nib).
pose proof(Yhw3 input ctxt s0 k out en mid bo arr idx w rows j n lower cell nib D Out At We Order Lo Span Live R U P Credit Cut Front Window Ne Below)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after & Clear & Inc).
assert(Cm:memory after=memory mid).
{ rewrite evaluate_eqn in Clear;cbn[evaluate_body eval]in Clear;destruct(is_valid_value _ _ _ _)in Clear;[injection Clear as <-;reflexivity|discriminate Clear]. }
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
lazymatch type of Exit with Yl ?x=_=>change(memory(Yl x)cell=memory s cell)end;rewrite Exit,F;change(memory after cell=memory b cell);rewrite Cm,Mid,Mem;reflexivity.
Qed.

Import QZM Qdf.
Import QhV.
Theorem YlN8 input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n cell ->Yfjr out bo arr idx w cell ->w2n nib+64<=w2n cell ->
forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Window Below s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time Nib;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;reflexivity].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(YlNW input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here(YzK s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
pose proof(YlNX input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower cell nib D Out Here(YzK s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia)Front Window Nib Below)as Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code(dec_clock s)=Yi)by(exact(YN _ _ C0 _ _(Yn _ _ _ _ _ _ Out Here))).
assert(Nm:FLOOKUP(globals mid)YaD=Some(ValWord nib))by(rewrite(Yao _ _(proj1 nibble_key_checked)(withdrawal_iteration,dec_clock s)C eq_refl _ _ Body);exact Nib).
change(memory mid cell=memory s cell)in Keep;rewrite <-Keep;exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time Nm).
Qed.
End QcW0.

Module Qau9.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import Qc0 QbSm Qg1 Qabq Qak QaM.
Import alist.
Import Qbeo QbSn Qil QaY Qd3.
Import QZM.
Import Qdf QaX QqA QKy QjX Qd4.
Import QeC.
Definition withdrawal_inputs {F} := @QeC.withdrawal_inputs F.
Definition withdrawal_merge:=Yyz(strlit "incorporate_tx_into_block")[].
Lemma returning_input_decl {F} root(start s t:state 64 F)key sh e q ret:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->
exists v z,eval s e=Some v /\reached root start q(set_var key v s) /\evaluate(q,set_var key v s)=(Some(panSem.Return ret),z) /\t=YcP s z key.
Proof.
intros Site Run;destruct(YES _ _ _ _ _ _ _ _ _ Site Run)as(v & z & V & _ & A & E).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x & y & X & Y & ->);rewrite V in X;injection X as <-;rewrite E in Y;injection Y as <-;exists v,z;auto.
Qed.
Lemma withdrawal_field_read {F}(s:state 64 F)pl off value v:Ya s(strlit "pl")pl ->Yj s pl off=panSem.Word value ->
eval s(panLang.Load One(Op asm.Add[Var Local(strlit "pl");Const(n2w off)]))=Some v ->v=ValWord value.
Proof.
intros P W;cbn[eval extra.OPT_MMAP];rewrite P;change(mem_load One(pl+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v ->v=ValWord value).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _);[unfold Yj in W;rewrite W;intros[= <-];reflexivity|discriminate].
Qed.
Import QcW0 QhV.
End Qau9.

Module QTb.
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
Import Qjx Qbm6 QsQ QbR Qaj.
Local Opaque guestAst Yi.
Import QbtS QBX QoD Qe4.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Import QaB QfZ Qae.
Import Qav4 Qgh Qe4 Qac Qbe Q8d QnZ QKz Qby5 Qat QJ QaZ QdT.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbCF Qby6 QbCG QaJ.
Import Qc0 QbSm Qg1 Qabq Qak QaM.
Import alist.
Import Qbeo QbSn Qil QaY Qd3.
Import QZM.
Import Qdf QaX QqA QKy QjX Qd4.
Import QeC.
Import Qau9.
Definition withdrawal_inputs {F} := @Qau9.withdrawal_inputs F.
Definition withdrawal_merge:=Qau9.withdrawal_merge.
Definition returning_input_decl {F} := @Qau9.returning_input_decl F.
Definition withdrawal_field_read {F} := @Qau9.withdrawal_field_read F.
End QTb.

Module QC4.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.

Import QdF Qfo.
Local Opaque evaluate Yi.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).

Import Qax.
Local Abbreviation YaiT := (Yh guestFn_update_builder_from_tx).
Import QiW QZ2 QUs QaXN QCp QagJ QJS QhO QaX QaB QKU Qaa QG QaI Qah Qth.
Definition YOM:=map strlit["idx_start_account";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition account_scan_writer f:=Yvy YhRl f ||Yvy YOM f.






Import QTb Qdf QaO QaT Qc8 Qab.
End QC4.

Module QaiP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Qdc Qax Qh3 Qch Qao QJ Qaf QT QN Qi5 QU QdF QC4 Qa1P Qaq9 Qd8 Qct.
Definition Yfhm:=map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition YYT:=map Yh[guestFn_add_balance_change;guestFn_add_nonce_change;guestFn_add_code_change;guestFn_bal_remove_change].
Definition YlIk:=Eval vm_compute in call_closure 5000[]Yfhm.
Definition YaSy(f:funname):=existsb(fun g=>bool_decide(g=f))YlIk.
Definition YeLW(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>YJk f &&negb(match args with Var Global k::_=>bool_decide(k=strlit "bal_accounts")|_=>false end)
|_=>false end.
Definition delete_start(p:prog 64):=match p with
|Dec k _ _(Dec t _ _(DecCall l _ f _(Seq(If _ _ _)_)))=>
bool_decide(k=strlit "klen") && bool_decide(t=strlit "stride") && bool_decide(l=strlit "leaf") && bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Definition Yfhq(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "bal_ensure_account") || bool_decide(f=strlit "htab_get")
|_=>false end.
Example vector_calls_checked:
forallb(YaE YeLW YaSy)(functions guestAst)=true /\
forallb(YaE delete_start YaSy)(functions guestAst)=true /\
forallb(YaE Yfhq Qct.writer_family)(functions guestAst)=true /\
delete_start(Yh guestFn_htab_del)=true /\
forallb(fun p=>excludes_site YeLW YaSy p &&excludes_site delete_start YaSy p &&
Yfhq p &&YBT p &&negb(YF5 p))YYT=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yldo:~List.In(strlit "idx_start_account")YaME.
Proof. intros[E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Lemma Yldk:~List.In(strlit "get_code")YaME.
Proof. intros[E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Local Opaque functions guestAst Yi.
Lemma Ybm8 f(vs:list(panSem.v 64))p ls rt:List.In f YOM ->List.In f YaME ->
lookup_code Yi f vs=Some(p,(ls,rt)) ->List.In p YYT.
Proof.
intros Name V Look;destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(False_rect _(Yldo V)).
- exact(False_rect _(Yldk V)).
- lookup_merge_table_body Look(Yh guestFn_add_balance_change);cbn[YYT List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_add_nonce_change);cbn[YYT List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_add_code_change);cbn[YYT List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_bal_remove_change);cbn[YYT List.map List.In];tauto.
Qed.
Lemma YhmP p:List.In p YYT ->
excludes_site YeLW YaSy p=true /\excludes_site delete_start YaSy p=true /\
Yfhq p=true /\YBT p=true /\YF5 p=false.
Proof.
intros I;destruct vector_calls_checked as(_ & _ & _ & _ & All);rewrite forallb_forall in All;specialize(All _ I).
repeat rewrite Bool.andb_true_iff in All;destruct All as((((A & B) & C) & D) & E);apply Bool.negb_true_iff in E;tauto.
Qed.

Lemma YlIo {F} p(s u:state 64 F):
List.In p YYT ->code s=Yi ->~reached p s(Yh guestFn_htab_del)u.
Proof.
intros P C At;destruct vector_calls_checked as(_ & Safe & _ & Yes & _).
destruct(YhmP p P)as(_ & Check & _).
pose proof(YaT _ _ Safe p s _ u C Check At);congruence.
Qed.
End QaiP.

Module QbCH.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qo2 QU.
Import words.
Import asm.
Import Qls QU.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Definition union_header(p:prog 64):=match p with
|Dec k One(panLang.Load One(Op asm.Add[Var Local src;panLang.Const off])) (Dec i One _(Seq(While _ _)_)) =>
bool_decide(k=strlit "cap" /\src=strlit "src" /\off=n2w 24 /\i=strlit "i")
|_=>false end.
Definition named_union f:=bool_decide(f=strlit "htab_union_into").


Local Opaque Yi evaluate guestAst.
End QbCH.

Module Qb9h.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qo2 QU.
Import words.
Import asm.
Import Qls QU.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbCH Qh3.
Import Qac QbD.
Import list.
Import QLZ QdF Qbi.
Import QWS QKU QwO Qar QaI Qad QaG QU QY QG QQ Qae Qab.
Import QUs QCp QaL.
Import QLU.
Definition YdL7 {F}(en:state 64 F)ts cell pins dst:=
exists(hp:word 64)r,Yv r=dst /\Yo en hp /\w2n hp<=w2n Yy /\Ybb en hp r /\
forall a,YD5 ts cell pins a ->YaKM hp r a.


Lemma Yj9J {F}(en z:state 64 F)ts cell pins dst key value ret:
mapped en ->YdL7 en ts cell pins dst ->
Ya en(strlit "t")dst ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(setter,en)=(Some(panSem.Return ret),z) ->forall a,YD5 ts cell pins a ->memory z a=memory en a.
Proof.
intros M(hp & r & <- & H & Fit & Ready & Sep)T K V Run a Own.
exact(YF4 en z hp r key value ret a Ready H Fit M T K V Run(Sep a Own)).
Qed.
End Qb9h.

Module QcEI.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qo2 QU.
Import words.
Import asm.
Import Qls QU.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbCH Qh3.
Import Qac QbD.
Import list.
Import QLZ QdF Qbi.
Import QWS QKU QwO Qar QaI Qad QaG QU QY QG QQ Qae Qab.
Import QUs QCp QaL.
Import QLU.
Import Qb9h Qbf Qa4 QZ Qaq.
Lemma Yj9H {F}(en:state 64 F)hp owns rows target ts cell pins:
Yo en hp ->w2n hp<=w2n Yy ->YcS en hp owns rows ->List.In target rows ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns ts 72 ->(exists b n,owns b n /\YA b n cell) ->
(forall off tab,List.In(off,tab)pins ->off+8<=72 /\tab<>Yv target /\
exists peer,List.In peer rows /\Yv peer=tab) ->
YdL7 en ts cell pins(Yv target).
Proof.
intros Hp Fit(Ready & Apart)Member Bounds Tx(base & bytes & Prior & InCell)Pins.
destruct(Ready target Member)as(Live & Frame);exists hp,target;split;[reflexivity|split;[exact Hp|split;[exact Fit|split;[exact Live|]]]].
intros addr[->|[->|(off & tab & Pin & [->| ->])]].
- exists base,bytes;destruct(Bounds _ _ Prior)as(L & Size & Top);split;[exact L|split;[exact Size|split;[exact Top|split;[apply(proj1(YeZ _ _)Frame);exact Prior|exact InCell]]]].
- destruct(Bounds _ _ Tx)as(L & Size & Top);exact(YeOp hp target owns ts 72 16 Frame Tx L Size Top ltac:(lia)).
- destruct(Bounds _ _ Tx)as(L & Size & Top);destruct(Pins _ _ Pin)as(Slot & _);exact(YeOp hp target owns ts 72 off Frame Tx L Size Top Slot).
- destruct(Pins _ _ Pin)as(_ & Ne & peer & In & <-).
pose proof(proj1(Ready peer In))as(L & Width & Wide & Content).
assert(Head:YV peer(Yv peer)88)by(left;auto).
destruct(Ycu en hp _ _ _ _ Content L Wide _ _ Head)as(Base & Size & Top).
exact(YeOp hp target(YV peer)(Yv peer)88 24
(Apart target peer Member In ltac:(congruence))Head Base Size Top ltac:(lia)).
Qed.
End QcEI.

Module QLj.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qo2 QU.
Import words.
Import asm.
Import Qls QU.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbCH Qh3.
Import Qac QbD.
Import list.
Import QLZ QdF Qbi.
Import QWS QKU QwO Qar QaI Qad QaG QU QY QG QQ Qae Qab.
Import QUs QCp QaL.
Import QLU QUa.
Import Qb9h Qbf Qa4 QZ Qaq.
Import QcEI Qbm Qa9 QaT QaO Qbb.
Definition YaQT {F}(en:state 64 F)base off:word 64:=
match Yj en base off with Word ptr=>ptr end.
Lemma YcgQ {F}(en:state 64 F)base specs items:
List.Forall2(YaP en base)specs items ->
map(YaQT en base)(map record_offset specs)=map Yv items.
Proof.
intros Rows;induction Rows as[|spec item rest more((Dom & Slot) & Width & Stride)Bind IH];[reflexivity|].
cbn[map];unfold YaQT at 1;rewrite Slot,IH;reflexivity.
Qed.
Lemma YfRg {A B:Type}(f:A->B)xs x y:List.NoDup(map f xs) ->List.In x xs ->List.In y xs ->
f x=f y ->x=y.
Proof.
induction xs as[|h tl IH];cbn;[tauto|].
intros ND X Y E;inversion ND as[|? ? Fresh Rest];subst.
destruct X as[<-|X],Y as[<-|Y];auto.
- exfalso;apply Fresh;rewrite E;apply in_map;exact Y.
- exfalso;apply Fresh;rewrite <-E;apply in_map;exact X.
Qed.
Definition YbWn(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off[24;32;48].

Lemma YlNw pins:
map fst pins=[24;32;48] ->YbWn pins.
Proof.
intros Offsets off tab Present;rewrite <-Offsets;exact(in_map fst pins(off,tab)Present).
Qed.

Lemma Yh5y pins:YbWn pins ->YZ2 pins.
Proof.
intros Peers off tab Present.
destruct(Peers off tab Present)as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma Yj9C {F}(en:state 64 F)tx pins fresh:
List.Forall2(YaP en tx)tx_rows fresh ->List.NoDup(map Yv fresh) ->
YbWn pins ->
(forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab) ->
forall off tab,List.In(off,tab)pins ->
off+8<=72 /\tab<>YaQT en tx 40 /\exists peer,List.In peer fresh /\Yv peer=tab.
Proof.
intros Bind ND Offsets Slots off tab In.
pose proof(YcgQ en tx _ _ Bind)as Rows.
pose proof(Offsets off tab In)as O.
assert(Here:List.In off(map record_offset tx_rows))by(destruct O as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Val:YaQT en tx off=tab)by(unfold YaQT;now rewrite(Slots _ _ In)).
split;[destruct O as[<-|[<-|[<-|[]]]];lia|split].
- intros Same;rewrite <-Rows in ND.
assert(E:off=40)by(apply(YfRg(YaQT en tx) (map record_offset tx_rows)off 40 ND Here ltac:(vm_compute;tauto));congruence).
destruct O as[<-|[<-|[<-|[]]]];discriminate E.
- assert(Mem:List.In tab(map Yv fresh))by(rewrite <-Rows,<-Val;apply in_map;exact Here).
apply in_map_iff in Mem as(peer & Eq & Peer);exists peer;auto.
Qed.
End QLj.

Module Qdok.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qo2 QU.
Import words.
Import asm.
Import Qls QU.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbCH Qh3.
Import Qac QbD.
Import list.
Import QLZ QdF Qbi.
Import QWS QKU QwO Qar QaI Qad QaG QU QY QG QQ Qae Qab.
Import QUs QCp QaL.
Import QLU.
Import Qb9h Qbf Qa4 QZ Qaq.
Import QcEI Qbm Qa9 QaT QaO Qbb.
Import QLj QbX Qb5 Qbn QdV QFq.
Lemma Yixh {A:Type}(xs ys:list A):List.NoDup(xs++ys) ->
List.NoDup ys /\(forall x,List.In x xs -> ~List.In x ys).
Proof.
induction xs as[|h tl IH];cbn;intros ND;[split;[exact ND|tauto]|].
inversion ND as[|? ? None Rest];subst;destruct(IH Rest)as(End & Disjoint).
split;[exact End|intros x[<-|In]Right;[apply None;apply in_or_app;auto|exact(Disjoint x In Right)]].
Qed.
Lemma Yj9G {F}(en:state 64 F)hp owns old fresh tx cell pins tab:
Yo en hp ->w2n hp<=w2n Yy ->YcS en hp owns(old++fresh) ->
List.NoDup(map Yv(old++fresh)) ->List.Forall2(YaP en tx)tx_rows fresh ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns tx 72 ->(exists b n,owns b n /\YA b n cell) ->
YbWn pins ->(forall off p,List.In(off,p)pins ->Yj en tx off=Word p) ->
(List.In tab(map Yv old) \/ tab=YaQT en tx 40) ->
YdL7 en tx cell pins tab.
Proof.
intros Hp Fit G ND Rows Bounds Tx Prior Offsets Slots Dest.
rewrite map_app in ND;destruct(Yixh _ _ ND)as(Fresh & Cross).
pose proof(Yj9C en tx pins fresh Rows Fresh Offsets Slots)as P.
assert(Bind:tab=YaQT en tx 40 ->List.In tab(map Yv fresh)).
{ intros ->;rewrite <-(YcgQ en tx _ _ Rows);apply in_map;vm_compute;tauto. }
assert(Any:List.In tab(map Yv(old++fresh))).
{ rewrite map_app;apply in_or_app;destruct Dest as[D|D];[left;exact D|right;exact(Bind D)]. }
apply in_map_iff in Any as(target & E & Mem);rewrite <-E.
refine(Yj9H en hp owns _ target tx cell pins Hp Fit G Mem Bounds Tx Prior _).
intros off p Pin;destruct(P off p Pin)as(Size & Ne & peer & In & Ptr).
split;[exact Size|split;[|exists peer;split;[apply in_or_app;auto|exact Ptr]]].
intros Same;destruct Dest as[OldPtr|Code];[|congruence].
apply(Cross tab OldPtr);rewrite <-E,<-Same,<-Ptr;apply in_map;exact In.
Qed.
End Qdok.

Module Qdol.
Import Qas.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qo2 QU.
Import words.
Import asm.
Import Qls QU.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbCH Qh3.
Import Qac QbD.
Import list.
Import QLZ QdF Qbi.
Import QWS QKU QwO Qar QaI Qad QaG QU QY QG QQ Qae Qab.
Import QUs QCp QaL.
Import QLU.
Import Qb9h Qbf Qa4 QZ Qaq.
Import QcEI Qbm Qa9 QaT QaO Qbb.
Import QLj QbX Qb5 Qbn QdV QFq.
Import Qdok.
Definition YhpW {F}(en:state 64 F)bs tx cell:=
exists hp owns old fresh,Yo en hp /\w2n hp<=w2n Yy /\YcS en hp owns(old++fresh) /\
List.NoDup(map Yv(old++fresh)) /\List.Forall2(YaP en bs)(block_rows++[YaC])old /\
List.Forall2(YaP en tx)tx_rows fresh /\(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
owns bs 80 /\owns tx 72 /\(exists b n,owns b n /\YA b n cell).
Theorem YlNL {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell:
YaV en bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->
YhpW en bs tx cell.
Proof.
intros(hp & old & fresh & H & _ & Hi & Order & _ & _ & _ & B & T & Unique & Gr & Bounds)Low High.
exists hp, (Yda(Ybp bs pl rows n log bo arr builder tx)tx),old,fresh.
split;[exact H|split;[exact Hi|split;[apply Y2c;exact Gr|split;[exact Unique|split;[exact B|split;[exact T|split;[exact Bounds|split;[|split]]]]]]]].
- left;left;auto.
- right;auto.
- exists(n2w 88),(w2n bs+80-88);split;[left;unfold Ybp;right;right;right;right;right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YlNK {F}(en:state 64 F)bs tx cell pins tab:
YhpW en bs tx cell ->YbWn pins ->
(forall off p,List.In(off,p)pins ->Yj en tx off=Word p) ->
((exists off,List.In off(map record_offset block_rows) /\Yj en bs off=Word tab) \/Yj en tx 40=Word tab) ->
YdL7 en tx cell pins tab.
Proof.
intros(hp & owns & old & fresh & H & Fit & Group & ND & B & T & Bounds & Bs & Tx & Cell)Offsets Slots D.
apply(Yj9G en hp owns old fresh tx cell pins tab H Fit Group ND T Bounds Tx Cell Offsets Slots).
destruct D as[(off & In & Field)|Field].
- left;rewrite <-(YcgQ en bs _ _ B).
assert(Ptr:YaQT en bs off=tab)by(unfold YaQT;now rewrite Field).
rewrite <-Ptr;apply in_map;rewrite map_app;apply in_or_app;auto.
- right;unfold YaQT;now rewrite Field.
Qed.
End Qdol.

Module Qdom.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaB QU QZ QQ QaO Qar QY Qac QbI QaT Qa4 Qbm QLj QbX Qaz Qdol QLU Qb9h.
Open Scope N_scope.
Lemma YjCk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->YbWn pins ->
(forall off tab,List.In(off,tab)pins ->Yj s tx off=Word tab) ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
forall a,YD5 tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Low High Offsets Bind addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Slots:forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab).
{ intros off tab In;change(Yj(Yl en)tx off=Word tab);rewrite Entry;exact(Bind off tab In). }
pose proof(YlNL en bs pl rows n bo arr tx log builder cell Ge Low High)as Group.
pose proof(YlNK en bs tx cell pins(Yv item)Group Offsets Slots(or_intror Se))as Layout.
intros a Read;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Yj9J en fin tx cell pins _ addr(n2w 1)rv Me Layout T K V Body a Read).
Qed.
End Qdom.

Module QcW1.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import Qbx QaO Qar QaL Qa9 Qa4 QbI Qbm.
Import lemmas.
Lemma YlEi {F}(en:state 64 F)bs pl rows n bo arr tx log builder(scratch:word 64)off tab hp:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->List.In off(map record_offset tx_rows) ->off+8<=72 ->
Yj en tx off=Word tab ->
forall a,a=(tx+n2w off)%w \/a=(tab+n2w 24)%w ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns(h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr0(b & len & Buf & Lo & E)High Row Off Slot a Sel.
unfold Yo in H;rewrite Ptr0 in H;injection H as <-;destruct Sel as[->| ->].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply in_map_iff in Row as(spec & <- & In).
destruct(Ybg en tx _ _ spec T In)as(pre & peer & post & Eq & (_ & Field) & Size & Stride).
rewrite Slot in Field;injection Field as Ptr.
assert(Member:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer Member)as(Ready & Apart).
assert(Head:YV peer(Yv peer)88)by(left;auto).
destruct(Yc1 en hp peer _ _ Ready Head)as(Start & End).
destruct(Apart b len _ _ Buf Head)as[Left|Right].
all:rewrite <-Ptr in *;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcW1.

Module Qa2X.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Import QUa.
Open Scope N_scope.
Import Qbx QaO Qar QaL Qa9 Qa4 QbI Qbm.
Import lemmas.
Import QLU QcW1.
Lemma YeRy {F}(en:state 64 F)bs pl rows n bo arr tx log builder(scratch:word 64)hp cell pins:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->w2n cell+8<=w2n scratch ->YZ2 pins ->
(forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab) ->
forall a,YD5 tx cell pins a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns Gr H Buf Below Old Offsets Slots a[->|[->|(off & tab & Pin & Sel)]].
- destruct Buf as(b & len & O & L & R);destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _).
unfold Yo in P;rewrite H in P;injection P as <-;lia.
- destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _);unfold Yo in P;rewrite H in P;injection P as <-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Offsets off tab Pin)as Row.
exact(YlEi en bs pl rows n bo arr tx log builder scratch off tab hp Gr H Buf Below Row
(Ydc3 off Row) (Slots off tab Pin)a Sel).
Qed.
End Qa2X.

Module Qdon.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import Qbx QaO Qar QaL Qa9 Qa4 QbI Qbm.
Import lemmas.
Import QLU QcW1.
Import QUa Qa2X Qf8 Qaz.
Lemma Yj9E {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:
let buf:=YE bs in YaV en bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->YZ2 pins ->
(forall off p,List.In(off,p)pins ->Yj en tx off=Word p) ->
forall a,YD5 tx cell pins a ->w2n a+8<=w2n buf \/w2n buf+52<=w2n a.
Proof.
intros buf Gr Low High Before Offsets Slots a Pin;pose proof Gr as(hp & old & fresh & Ptr & Rest).
destruct(YeRy en bs pl rows n bo arr tx log builder buf hp cell pins Gr Ptr
(ex_intro _ buf(ex_intro _ 64(conj(active_key_region bs pl rows n bo arr tx log builder)(conj(N.le_refl _)(N.le_refl _)))))
High ltac:(lia)Offsets Slots a Pin)as(_ & Away);lia.
Qed.
End Qdon.

Module QcrT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QdV QaB QU QY QQ QbX QA0 Qf8 Qaz QLU QLj Qdom Qdon Qbe QWI Qab Qag QLH Qat QbD QcQ Qam Q1r Qdl Qbd.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yhwn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->YbWn pins ->
(forall off tab,List.In(off,tab)pins ->Yj s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,YD5 tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Lc Hc Offsets Slots Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- intros a _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz & Around);
pose proof(Y2C entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
assert(BeforeWords:forall a,YD5 tx cell pins a ->memory z a=memory s a).
{ intros a Pin;rewrite <-(f_equal fst Before:memory en=memory s);apply Around.
exact(Yj9E s bs pl rows n bo arr tx log builder cell pins G Lo Floor Hc(Yh5y pins Offsets)Slots a Pin). }
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
assert(SlotsU:forall off tab,List.In(off,tab)pins ->Yj u tx off=Word tab).
{ intros off tab I;unfold Yj;change(memory z(tx+n2w off)%w=Word tab);rewrite BeforeWords;[exact(Slots off tab I)|right;right;exists off,tab;auto]. }
pose proof(YjCk u mid bs pl rows n bo arr tx log builder cell pins Mu Gz0 Lc Hc Offsets SlotsU ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as W.
pose proof(YP _ _ _ _ Write Mu)as Mm.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
intros a Pin;rewrite(f_equal fst All:memory t=memory mid),(W a Pin);exact(BeforeWords a Pin).
Qed.

Theorem YhwS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
(forall off tab,List.In(off,tab)pins ->Yj s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,YD5 tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Key Lo High C Before Offsets Slots Run.
exact(Yhwn s t bs pl rows n bo arr tx log builder cell pins ret M G Key Lo High C Before(YlNw pins Offsets)Slots Run).
Qed.
End QcrT.

Module Qa5m.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.

Import QdF Qfo.
Local Opaque evaluate Yi.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).

Import Qax.
Local Abbreviation YaiT := (Yh guestFn_update_builder_from_tx).
Import QiW QZ2 QUs QaXN QCp QagJ QJS QhO QaX QaB QKU Qaa QG QaI Qah Qth.
Import QC4 QLU Qbl.
Import QarJ Qaq9 QQ Qab.
Definition YlVo(ts cell:word 64)(pins:list(N*word 64)) (old:YxR):heap_assertion.
Proof.
refine {|cells:=YD5 ts cell pins;holds:=fun m=>forall a,YD5 ts cell pins a ->m a=old a|}.
intros m m' Same H a P;exact(eq_trans(Same a P)(H a P)).
Defined.
Import QcrT QbX Qaz QY.
Open Scope N_scope.
End Qa5m.

Module Q7m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QdK QaS.
Import QbmK QaZF QGK Qgn QbbH QmM QaF Qa7 QaP QJ.
Import Qac Qcp3 QabT Q66 QgP QaI QsO QmG QaX QX4 QaNg.
Import QboL Qr4 Qc9.
Import QaL Qjd Qea QY.
Import alignment byte.
Definition Yca1(tab keys stride nodes leaf key:word 64)(a:word 64):Prop:=
(exists i,In i[0;8;32;40;56] /\a=(tab+n2w i)%w) \/a=YbJ nodes leaf(n2w 24) \/
exists i,i<20 /\(a=byte_align(YaZ1 keys stride leaf+n2w i)%w \/a=byte_align(key+n2w i)%w).
Definition Y9a {F}(s:state 64 F)tab keys stride nodes leaf key:=
Yaj s tab 0(n2w 20) /\Yaj s tab 8 stride /\Yaj s tab 32 keys /\
Yaj s tab 40 nodes /\Yaj s tab 56 leaf /\Ykm s nodes leaf 24(n2w 160) /\
leaf<>n2w 0 /\~Y5o s(YaZ1 keys stride leaf)key 20.
Lemma YdXy {F}(s:state 64 F)tab keys stride nodes leaf key accept:
Y9a s tab keys stride nodes leaf key ->accept nodes leaf ->Yb88 s tab key accept.
Proof.
intros(Size & Stride & Keys & Ns & Root & Tag & NZ & Same)Allowed.
exists keys,stride,nodes,leaf,(fun i=>i=leaf),(fun _:word 64=>n2w 160).
split;[exact Size|split;[exact Stride|split;[exact Keys|split;[exact Ns|split;[exact Root|split]]]]].
- intros i ->;split;[exact Tag|split;[lia|contradiction]].
- split;[reflexivity|intros i -> _;auto].
Qed.
Lemma Yc9L {F}(s t:state 64 F)tab keys stride nodes leaf key:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yca1 tab keys stride nodes leaf key a ->memory t a=memory s a) ->
Y9a s tab keys stride nodes leaf key ->Y9a t tab keys stride nodes leaf key.
Proof.
intros Dom Endian Keep(Size & Stride & Keys & Ns & Root & [Tag InDom] & NZ & Equal).
assert(Header:forall i v,In i[0;8;32;40;56] ->Yaj s tab i v ->Yaj t tab i v).
{ intros i v Listed[D W];split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|left;exists i;auto]]. }
unfold Y9a;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split]]]]].
- split;[unfold Yfa;rewrite Keep;[exact Tag|right;left;reflexivity]|rewrite Dom;exact InDom].
- split;[exact NZ|];intros(i & x & y & Bound & X & Y & D);apply Equal;exists i,x,y;split;[exact Bound|].
unfold Yg7,mem_load_byte in *;rewrite Dom,Endian,Keep in X by(right;right;exists i;auto).
rewrite Dom,Endian,Keep in Y by(right;right;exists i;auto);auto.
Qed.
Definition Y4p(read:footprint)(old:YxR):heap_assertion.
Proof.
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Q7m.

Module QbhP.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QaDm Qvd.
Theorem YfpL {F}(storage:bool)root(start s t:state 64 F)a buf hp rv:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
Yo s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy ->
(forall(vs:list(panSem.v 64))body ls rt en u val,
lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
reached root start(Yhh storage)s ->Ya s(strlit "kb")buf ->
evaluate(Yhh storage,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Buffer Away H Old High Setter At K Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ptr & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(YdK _ mid(n2w(YaWa storage))ptr(YN _ _(proj1 M)_ _ Enter)eq_refl Get)as(base & Ptr & Grow & Hi & -> & Mem & G).
change(Yo s base)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow High);assert(Fit:w2n hp+YaWa storage<=dimword 64)by(destruct storage;cbn[YaWa]in *;change(w2n(n2w 32:word 64))with 32 in * || change(w2n(n2w 80:word 64))with 80 in *;pose proof(w2n_lt Yy);lia).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a).
transitivity(memory mid a);[|rewrite Mem;reflexivity].
refine(YiJ7 storage root start a buf hp M Buffer Away Old Fit Setter _ _ rv Post _(YaS _ _ _)Tail).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
End QbhP.

Module QRt.
Import Base.
Import words.
Import lemmas.
Import Qbn QZ.
Open Scope N_scope.

Import Qas.
Definition YbBS bs pl rows n log bo arr region tx:=
Ybp bs pl rows n log bo arr(YoM region)(Ypo region tx).
Lemma active_key_region bs pl rows n log bo arr region tx buf:
YbDi region buf ->w2n buf+64<=w2n tx ->
exists b len,YbBS bs pl rows n log bo arr region tx b len /\w2n b<=w2n buf /\w2n buf+64<=w2n b+len.
Proof.
intros Bind End;destruct(YhNW region tx buf Bind End)as(L & H).
exists(YoM region),(w2n(Ypo region tx)-w2n(YoM region));split;[|lia].
unfold YbBS,Ybp;tauto.
Qed.
End QRt.

Module QXm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Import QUa.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Definition Yfjm {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab,reached Ygz s setter en ->FLOOKUP(globals en)(Yae false)=Some(ValWord tab) ->
exists h r,Yo en h /\w2n h<=w2n Yy /\Yv r=tab /\Ybb en h r /\
forall a,(active_record_cells bs tx(old++fresh)a \/YD5 tx cell pins a) ->YaKM h r a.
Theorem Yhwu {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder buf cell pins rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygz s ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->YbDi builder buf ->w2n buf+64<=w2n tx ->
Ya s(strlit "kb")buf ->YZ2 pins ->YaV s bs pl rows n bo arr tx log builder ->
YvD s tx pins ->Yfjm s bs pl rows n bo arr tx log builder cell pins ->
evaluate(Ygz,s)=(Some(panSem.Return rv),t) ->
YaV t bs pl rows n bo arr tx log builder /\forall a,YD5 tx cell pins a ->memory t a=memory s a.
Proof.
intros M Base At Floor Prior Low Lo Hi K Off Group Pins Sites Run.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as C.
pose proof Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & _).
destruct(Yhk Ygz s t(w2n hp)rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(stop & Ptr & Grow).
assert(Range:Yf4 s).
{ exists hp;split;[exact H|unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max A)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Ygz,s)
At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:Yda(Ybp bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
assert(Keep:forall xs ys,List.Forall2(YaP s bs)(block_rows++[YaC])xs ->
List.Forall2(YaP s tx)tx_rows ys ->YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall a,(active_record_cells bs tx(xs++ys)a \/YD5 tx cell pins a) ->memory t a=memory s a).
{ intros xs ys X Y All a Owned.
assert(Geo:w2n a+8<=w2n hp /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a)).
{ destruct Owned as[[Bound|[Bound|(r & b & len & R & Seg & Cell)]]|Pin].
- unfold YA in Bound;lia.
- unfold YA in Bound;lia.
- destruct(proj1 All r R)as(Ready & Apart);pose proof(Yc1 s hp r b len Ready Seg)as Span.
pose proof(Apart _ _ _ _ Region Seg)as Away;unfold YS in Away;unfold YA in Cell;lia.
- refine(YeRy s bs pl rows n bo arr tx log builder buf hp cell pins Group H _ Hi ltac:(lia)Off
(fun off tab I=>proj2(proj1(Pins off tab I)))a Pin).
exists base0,size0;split;[exact Region|lia]. }
refine(YfpL false Ygz s s t a buf hp rv Ms ltac:(pose proof(w2n_lt tx);lia) (proj2 Geo)H(proj1 Geo)Max _(reached_root _ _)K Run).
intros vs cmd ls rt en fin val Look Site Do;lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ycg8 false s en C Site)as(tab & key & value & Name & Tab & Key & Val).
destruct(Sites hp xs ys H X Y All en tab Site Name)as(top & r & Hp & Lim & <- & Ready & Sep).
exact(YF4 en fin top r key value val a Ready Hp Lim(path_mapped _ _ _ _ Ms Site)Tab Key Val Do(Sep a Owned)). }
split.
- refine(YcGR s t bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+ exact(Yao _ _(proj1 block_pointer_after_init)(Ygz,s)C eq_refl _ _ Run).
+ exact(Yao _ _(proj1 message_transaction_pointer)(Ygz,s)C eq_refl _ _ Run).
+ intros xs ys X Y All a Owned;exact(Keep xs ys X Y All a(or_introl Owned)).
- intros a Owned;exact(Keep old fresh B T Gr a(or_intror Owned)).
Qed.
End QXm.

Module QbfR.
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
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Definition Yfx1 {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab h,reached Ygz s setter en ->FLOOKUP(globals en)(Yae false)=Some(ValWord tab) ->
Yo en h ->exists r,Yv r=tab /\Ybb en h r /\Yat(YLc bs tx(old++fresh))r.
Theorem YhQP {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:
code s=Yi ->88<=w2n cell ->w2n cell+8<=w2n bs ->YZ2 pins ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
Yfx1 s bs pl rows n bo arr tx log builder ->Yfjm s bs pl rows n bo arr tx log builder cell pins.
Proof.
intros C Low Before Off G Pin Dest hp old fresh H Bl Tx Gr en tab At Name.
destruct G as(h & xs & ys & P & Al & Max & BFit & TFit & _).
unfold Yo in P;rewrite H in P;injection P as <-.
destruct(Yo8 YaLs Ygz s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))At eq_refl)as(next & Heap & Grow & Limit).
destruct(Dest hp old fresh H Bl Tx Gr en tab next At Name Heap)as(r & Key & Ready & Apart).
exists next,r;split;[exact Heap|split;[exact Limit|split;[exact Key|split;[exact Ready|]]]].
exact(Yk7v s bs tx cell pins old fresh hp _ next r Low Before BFit TFit Off Pin Tx Gr Grow Apart).
Qed.
End QbfR.

Module QaQ1.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QaDm Qvd.
Import QbM Qh3 Qax Qbi Qaf.
Definition YcQg(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>YJk f|_=>false end.
Example fill_routines_no_setter:
forallb(YaE YcQg YL2)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section BeforeSet.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64).
Hypothesis M:mapped start.
Definition Ydz0 p:=forall(s en:state 64 F)site,reached root start p s ->
Ya s(strlit "kb")buf ->Ya s(strlit "rec")rec ->
reached p s site en ->YcQg site=true ->memory en a=memory s a.
Lemma Ykda p q:
excludes_site YcQg YL2 p=true ->
framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->
YaV9 root start a buf rec p ->Ydz0 q ->Ydz0(Seq p q).
Proof.
intros No K R P Q s en site Visit KB Rec At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ fill_routines_no_setter _ _ _ _(YN _ _(proj1 M)_ _ Visit)No Tail)as Bad;congruence.
- lazymatch goal with Run:evaluate(p,s)=(None,_)|-_=>
rewrite <- (P _ _(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))KB Rec Run);
apply(Q mid en site(reached_child _ _ _ _ _ _ Visit Edge));[unfold Ya;rewrite(Ybl _ _ K _ _ _ Run Logic.I);exact KB|
unfold Ya;rewrite(Ybl _ _ R _ _ _ Run Logic.I);exact Rec|exact Tail|exact Mark]end.
Qed.
Lemma YiKq args e:Ydz0(Seq(Call(Some(None,None))(strlit "htab_set")args)(panLang.Return e)).
Proof.
intros s en site Visit KB Rec At Mark;pose proof(YN _ _(proj1 M)_ _ Visit)as C.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|];inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(_ & <-)|(body & u & E & Next)];[reflexivity|];inversion E;subst.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(YaT _ _ fill_routines_no_setter _ _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)E))No Next)as Bad;congruence.
- destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(p & u & E & _)];[discriminate Mark|inversion E].
Qed.
End BeforeSet.
Theorem YhQW {F} storage root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
w2n a+8<=w2n rec ->w2n rec+YaWa storage<=dimword 64 ->Ydz0 root start a buf rec(YbsI storage).
Proof.
intros M Fit Away Old Room;destruct storage;cbn[YaWa]in Room;
cbn[YbsI YdhM Yh guestFn_idx_start_account guestFn_idx_start_storage body].
all: repeat first[apply YiKq;exact M|apply Ykda;[exact M|reflexivity|reflexivity|reflexivity| |]|
apply Yf82;[reflexivity|reflexivity| |]|apply Yf81|
solve[apply(Yf80 root start a buf rec _ M Fit Away);unfold YAK;auto 6]|
solve[eapply(Ycpk root start a buf rec _ M Old Room 0);lia]|
solve[eapply(Ycpk root start a buf rec _ M Old Room 8);lia]|
solve[eapply(Ycpk root start a buf rec _ M Old Room 16);lia]].
all:intros st t At K R Run.
all:first[exact(YezL st t rec a(YN _ _(proj1 M)_ _ At)R Room Old Run)|
eapply(YezJ st t rec _ a(YN _ _(proj1 M)_ _ At)R Room Old);exact Run].
Qed.
End QaQ1.

Module QaII.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QaDm Qvd.
Import QbM Qh3 Qax Qbi.
Import QaQ1 Qao Qch Qaf.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem Yboj {F}storage(s en:state 64 F)hp buf:
let allocation:=Yhh storage in
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached allocation s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof.
intros allocation M Hp Max KB Fit At a Old Away;pose proof(proj1 M)as C.
destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
assert(Mark:YcQg site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];exact Name).
change(memory caller a=memory s a).
destruct(Ya5 _ _ _ _ Site)as[(<- & <-)|(sub & y & E & Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
change(child_run(DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(YaWa storage))](YbsI storage))s sub y)in E;inversion E;subst.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(YaT _ _ fill_routines_no_setter _ _ _ _(YN _ _ C _ _ Visit)No Next)as Bad;congruence.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as Ebody Els Eshape;rewrite <-Ebody,<-Els in *|discriminate Look].
lazymatch goal with Run:evaluate(?p,?st)=(Some(panSem.Return ?v),?mid)|-_ =>
destruct(YdK st mid(n2w(YaWa storage))v(eq_trans eq_refl C)eq_refl Run)as(base & Ptr & Grow & Hi & -> & Mem & G)end.
change(Yo s base)in Ptr;unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Grow Max).
assert(Width:w2n(n2w(YaWa storage):word 64)=YaWa storage)by(destruct storage;reflexivity).
rewrite Width in Grow.
lazymatch type of Next with reached _ ?st _ _=>
transitivity(memory st a);[refine(YhQW storage allocation s a buf hp M Fit Away Old ltac:(pose proof(w2n_lt Yy);lia)
st caller site Visit _(YaS _ _ _)Next Mark);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact KB|
change(memory u a=memory s a);rewrite Mem;reflexivity]end.
Qed.


Theorem YhBN {F}(s en:state 64 F)hp buf:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached Ygz s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof. exact(Yboj false s en hp buf). Qed.
End QaII.

Module QaLI.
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
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Definition Yf8M {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:=
forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) /\Ybb s hp r /\
Yat(YLc bs tx(old++fresh))r /\
Yat(fun b len=>b=buf /\len=64)r.
Example fill_preserves_builder_index:
forallb(Qah.entry_ok(Yae false)YL2)(functions guestAst)=true /\
keeps_key(Yae false)YL2 Ygz=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf8N {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
YaV s bs pl rows n bo arr tx log builder ->
Yf8M s bs pl rows n bo arr tx log builder buf ->
Yfx1 s bs pl rows n bo arr tx log builder.
Proof.
intros M KB Fit G Layout hp old fresh H Bl Tx Gr en tab h At Name Heap.
destruct G as(h0 & xs & ys & P & Al & Max & _);unfold Yo in P;rewrite H in P;injection P as <-.
destruct(Layout hp old fresh H Bl Tx Gr)as(r & Global & Ready & Apart & Scratch).
rewrite(proj2(Yam _ _(proj1 fill_preserves_builder_index)_ _ _ _(proj1 M)(proj2 fill_preserves_builder_index)At)),Global in Name;injection Name as <-.
exists r;split;[reflexivity|split;[|exact Apart]].
destruct(Yo8 YaLs Ygz s en setter(w2n hp)
setter_floor_checked(proj1 M)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))At eq_refl)as(next & P & Grow & Limit).
unfold Yo in P;rewrite Heap in P;injection P as <-.
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ylh s en hp h _ _ _(table_lanes r)_ Content Grow Width eq_refl
(YbN _ _ _ _ At)(reached_byte_order _ _ _ _ At)_).
intros b len a Seg Cell;destruct(Ycu s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
pose proof(Scratch buf 64 b len(conj eq_refl eq_refl)Seg)as Away.
apply(YhBN s en hp buf M H Max KB Fit At a);unfold YA in Cell;unfold YS in Away;lia.
Qed.
End QaLI.

Module QF3.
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
Definition YC6 {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:=
forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp(Yda(Ybp bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) /\Yas r=28 /\w2n arr+128<=w2n(Yv r) /\
Yay s hp r /\Yat(YLc bs tx(old++fresh))r /\Yat(fun b len=>b=buf /\len=64)r.
Lemma Yfm4 {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:
YC6 s bs pl rows n bo arr tx log region buf ->Yf8M s bs pl rows n bo arr tx log region buf.
Proof.
intros Active hp old fresh H Bl Tx Gr;destruct(Active hp old fresh H Bl Tx Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
exists r;exact(conj Name(conj(YaO s hp r Ready)(conj Apart Scratch))).
Qed.
Definition YiSb:=Eval vm_compute in call_closure 5000[] [strlit "state_fresh_tx"].
Definition YbHg f:=existsb(fun k=>bool_decide(k=f))YiSb.
Example fresh_keeps_index_global:
forallb(Qah.entry_ok(Yae false)YbHg)(functions guestAst)=true /\
keeps_key(Yae false)YbHg Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End QF3.

Module QaWJ.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import Qaq Qx1 QbT Qli.
Import Qco Qe2.
Theorem YeT3 {F}(s t:state 64 F)ad heap tab key ret(owns:state 64 F->word 64->Prop)segments:
mapped s ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->
Ya s(strlit "ad")ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->Ya s(strlit "addr")key ->
Ym3 s heap tab 20 24 segments(fun u=>owns(Yl u)) ->
YacP s segments(fun u=>owns(Yl u))ad ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(YVS,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ad /\exists stop,Yo t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n Yy /\
Ym3 t stop tab 20 24 segments(fun u=>owns(Yl u)) /\Ywi t tab(owns(Yl t)) /\owns(Yl t)ad /\Y43 s t segments.
Proof.
intros M H Al High Base Ad Tab Key Table New Bounds Query Fit Run.
destruct(YaB(Call(Some(None,None))_ _)_ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(YcW s mid None _ _ Call)as(b & ls & sh & v & z & Entry & E & Frame & Loc).
destruct Entry as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tab,Key,Ad in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?en)=_=>set(entry:=en)in * end.
rewrite evaluate_eqn in Back;cbn[evaluate_body eval]in Back;rewrite Loc in Back;change(FLOOKUP(YCU s None(v)) (strlit "ad"))with(FLOOKUP(locals s)(strlit "ad"))in Back;rewrite Ad in Back;injection Back as <- <-.
destruct(Ykj7 entry z tab heap key ad v 20 24 3 segments(fun u=>owns(Yl u))Table New Bounds Query Fit H Al High Base(or_introl(or_introl eq_refl))eq_refl M eq_refl eq_refl eq_refl E)
as(stop & Ptr & Align & Space & Index & Rows).
assert(Kept:Y43 entry z segments).
{ destruct Table as[Empty|(Live & _)].
- exact(proj2(proj2(YbZc entry z tab heap 20 24 segments key ad v Empty Bounds H High M eq_refl eq_refl eq_refl E))).
- exact(proj2(YcpJ entry z tab heap key ad v 20 24 3 segments Live Bounds Query Fit H Al High Base(or_introl(or_introl eq_refl))eq_refl M eq_refl eq_refl eq_refl E)). }
split;[reflexivity|exists stop;split;[change(Yo(Yl mid)stop);rewrite Frame;exact Ptr|split;[exact Align|split;[exact Space|]]]].
change(Ym3(Yl mid)stop tab 20 24 segments(fun u=>owns(Yl u)) /\Ywi(Yl mid)tab(owns(Yl mid)) /\owns(Yl mid)ad /\Y43 s(Yl mid)segments);rewrite Frame;exact(conj Index(conj Rows(conj(New z Kept)Kept))).
Qed.
End QaWJ.

Module QaVZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QPj.
Definition Ybm5(p:prog 64):=match p with
|Seq(Call _ f[Var Global tab;Var Local addr;Var Local ad])(panLang.Return(Var Local x))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "bal_accounts" /\addr=strlit "addr" /\ad=strlit "ad" /\x=strlit "ad")
|_=>false end.
Example account_publish_observer:forallb(YaE Ybm5 writer_family)(functions guestAst)=true /\
forallb(YaE Ybm5 Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yd7I {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YVS s ->
Yo s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YAX Ybm5(proj1 account_publish_observer)(proj2 account_publish_observer)
eq_refl eq_refl eq_refl start s YVS M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End QaVZ.

Module QaZU.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import Qe4 Qc2.
Theorem Yd7l {F}(s t:state 64 F)ad accounts key rv:
mapped s ->Yo s ad ->sourceBase<=w2n ad ->w2n ad<=w2n Yy ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
evaluate(YUw,s)=(Some(panSem.Return rv),t) ->
exists entry fin tab1,reached YUw s Y3h entry /\evaluate(Y3h,entry)=(Some(panSem.Return rv),fin) /\
Yl t=Yl fin /\mapped entry /\Yo entry tab1 /\sourceBase<=w2n tab1<=w2n Yy /\aligned 3 tab1 /\
Ya entry(strlit "ad")ad /\w2n ad+40<=w2n tab1 /\FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts) /\
Ya entry(strlit "addr")key /\memory entry=memory s /\memaddrs entry=memaddrs s /\be entry=be s.
Proof.
intros M H Low High Table Key Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root YUw s)Run)as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => destruct(YdK en z(n2w 40)val(proj1 M)eq_refl Call)as(p & Ptr & Grow & Limit & -> & Mem & G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
set(tab1:=Yaa ad(n2w 40)).
specialize(Grow High);change(w2n ad+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(YP _ _ _ _ Call M).
assert(He:Yo entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord accounts));rewrite G,FLOOKUP_UPDATE;exact Table).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Endian & _).
exists entry,u,tab1;split;[exact At|split;[exact Tail|split;[exact Exit|split;[exact Me|split;[exact He|]]]]].
split;[split;[lia|exact Limit]|split;[apply aligned_align|split;[exact(YaS _ _ _)|split;[exact Grow|split;[exact Te|]]]]].
split;[unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact(conj Mem(conj Dom Endian))].
Qed.
End QaZU.

Module QaZV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QPj.
Import QaVZ Qbi QaP QS5 Qjb.
Definition YhuV:=Eval vm_compute in grow_preparation 12[strlit "htab_new";strlit "lst_new";strlit "htab_set"].
Definition YbTh f:=existsb(fun k=>bool_decide(f=k))YhuV.
Example no_nested_account_publish:forallb(YaE Ybm5 YbTh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ycwg(p:prog 64):=forall F(s t:state 64 F),code s=Yi ->reached p s YVS t ->
FLOOKUP(locals t)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Lemma YfVj p:excludes_site Ybm5 YbTh p=true ->Ycwg p.
Proof.
intros Ex F s t C At;discriminate(YaT Ybm5 YbTh no_nested_account_publish _ _ _ _ C Ex At).
Qed.
Lemma Yk7V a p:excludes_site Ybm5 YbTh a=true ->
framed(strlit "addr")a=true ->Ycwg p ->Ycwg(Seq a p).
Proof.
intros Ex Frame Tail F s t C At;destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- exact(YfVj _ Ex F _ _ C More).
- match goal with Run:evaluate(_,_)=_ |- _=>rewrite(Tail F _ _(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)More);exact(Ybl _ _ Frame _ _ _ Run Logic.I)end.
Qed.
Lemma YhKb k sh f args p:YbTh f=true ->k<>strlit "addr" ->
Ycwg p ->Ycwg(DecCall k sh f args p).
Proof.
intros Allowed Other Tail F s t C At;destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh Ybm5 YbTh no_nested_account_publish _ _ _ _ _ _ C Enter Allowed)as Ex;
pose proof(YaT Ybm5 YbTh no_nested_account_publish _(set_locals ls(dec_clock s))_ _ C Ex More)as Bad;discriminate Bad end.
- lazymatch type of More with reached _ ?u _ _=>assert(Cu:code u=Yi)by(match goal with Run:evaluate(_,_)=_ |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)end);rewrite(Tail F u t Cu More)end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem Yd7H:Ycwg Y3h.
Proof.
unfold Y3h,YUw,YetW;cbn[Yh guestFn_bal_ensure_account body].
repeat first[apply Yk7V;[vm_compute;reflexivity|reflexivity|]|
apply YhKb;[vm_compute;reflexivity|discriminate|]|apply YfVj;vm_compute;reflexivity].
Qed.
End QaZV.

Module Q1P.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import QeB QmA QaQl Qbn.
Definition Y3d(tab last hp base:word 64)len :=
88<=w2n base /\24<=len /\w2n base+len<=w2n hp /\
(w2n base+len<=w2n tab \/ w2n last<=w2n base).
Theorem YeAF {F}(s:state 64 F)tab buf hp:
initialized_builder_tables s tab buf Yvp ->w2n buf<=w2n hp ->
exists last,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last) /\w2n tab+88<=w2n last /\w2n last<=w2n buf /\
YyJ s hp tab 20 24(Y3d tab last hp).
Proof.
intros(last & Name & Size & Empty & Rest)Fit.
assert(Index:FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last))by(destruct Rest as(b & Index & _);exact Index).
assert(Low:w2n last<=w2n buf)by(destruct Rest as(b & _ & S & _ & c & _ & T & _ & U);cbn in U;lia).
exists last;split;[exact Name|split;[exact Index|split;[exact Size|split;[exact Low|]]]].
destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros base len(_ & _ & _ & Away);destruct Layout as((TN & NO & _) & TK & KN & _).
unfold Ynz,YS;destruct Away;[repeat split;left;lia|repeat split;right;lia].
Qed.
End Q1P.

Module QcrU.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Theorem YgI3 {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
YAE s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let slots:=if spare then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\forall later:word 64,w2n hp<=w2n later ->
YAE t l base later(count+1)slots width frame.
Proof.
intros M H Limit L W((D & Nn & K) & Size & Cap & Width & Span & Apart)Run;cbn zeta.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Room).
destruct(Ycbj s t l data(n2w count)(n2w cap)(n2w width)rv L W D Nn K Lt Run)as(-> & Count & Keep).
split;[reflexivity|intros later High;split].
+ unfold YfF;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold Yj;rewrite Keep;[exact D|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact K|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
+ split;[lia|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst count.
destruct(Yf2d s t l hp cap width rv M H Limit(proj2 Fit)L W Nn K Run)as(-> & Base & Number & Capacity & End & Keep).
split;[reflexivity|intros later High;split;[exact(conj Base(conj Number Capacity))|]].
split;[lia|split;[lia|split;[exact Width|split;[nia|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|split;[left;exact Old|exact Header]].
Qed.
End QcrU.

Module QcW2.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import QcrU Qbo9.
Theorem YfqB {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YAE s l data hp count cap width frame ->
evaluate(Ybmn,s)=(Some(panSem.Return rv),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\ w2n l+24<=w2n base /\
forall later:word 64,w2n hp<=w2n later ->YAE t l base later(count+1)slots width frame.
Proof.
intros M H High L W Id BeforeData BeforeHeap Layout E;cbn zeta.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:YAE entry l data hp count cap width frame)by exact Layout.
destruct(YgI3 entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w width)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:Ya writer(strlit "e")ptr)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbE writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(Ybi _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
split;[reflexivity|split;[exact Below|]];intros later HighLater.
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*width).
{ unfold ptr;rewrite word_mul_n2w;apply Yq;pose proof(w2n_lt Yy);nia. }
assert(Keep:forall off,off<=16 ->Yj u l off=Yj z l off).
{ intros off Bound;unfold Yj;rewrite Cells;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt base);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))].
change(YfF u l base(count+1)slots);unfold YfF;rewrite !Keep by lia;exact Words.
Qed.
End QcW2.

Module QaiQ.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbo9 Qpi.
Import QcW2.
Theorem Yfx8 {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YAE s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr base used slots,rv=ValWord ptr /\w2n l+24<=w2n base /\ w2n base<=w2n ptr /\w2n ptr+width<=w2n base+slots*width /\
((base=data /\slots=cap) \/(base=hp /\slots=cap*2)) /\ (used=count \/used=count+1) /\forall later:word 64,w2n hp<=w2n later ->YAE t l base later used slots width frame.
Proof.
intros M H High L W Id BelowL BelowH Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(YsV s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsV _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq YRo Ybmn,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data /\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l /\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YRo,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(Yhmg data count width 0 start z rv ltac:(lia)P J N Sz R)as(j & Lt & ->).
pose proof(YIJ YRo eq_refl start z _(proj1 M)R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply Yq;pose proof(w2n_lt Yy);lia).
exists(data+n2w(j*width))%w,data,count,cap;split;[reflexivity|split;[exact BelowL|]].
rewrite Addr;split;[lia|split;[lia|split;[left;auto|split;[now left|]]]];intros later HighLater.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Fr).
split;[change(YfF z l data count cap);unfold YfF,Yj;rewrite Mem;exact(proj1 Layout)|].
split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a A;destruct(Apart a A)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- pose proof(YIJ YRo eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybl(strlit "l")YRo eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybl(strlit "esz")YRo eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybl(strlit "idx")YRo eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yo q hp)by(unfold Yo;rewrite G;exact H).
assert(Aq:YAE q l data hp count cap width frame)by(unfold YAE,YfF,Yj;rewrite Mem;exact Layout).
destruct(YfqB q z l data hp count cap width frame idx rv(YP _ _ _ _ R M)Hq High Lq Wq Iq BelowL BelowH Aq Final)as(-> & Below & Post).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
destruct(Post hp(N.le_refl _))as(_ & Size & _ & _ & Limit & _).
assert(Addr:w2n(base+n2w count*n2w width)%w=w2n base+count*width)by(rewrite word_mul_n2w;apply Yq;pose proof(w2n_lt Yy);nia).
exists(base+n2w count*n2w width)%w,base,(count+1),slots;split;[reflexivity|split;[exact Below|]].
rewrite Addr;split;[lia|split;[nia|split;[unfold base,slots;destruct(count<?cap);auto|split;[now right|exact Post]]]].
Qed.
End QaiQ.

Module Qb9i.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
End Qb9i.

Module QagK.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Import Qb9i QbF9 QcN.
Inductive builder_row_kind:= BalanceRow | CodeRow | StorageRow.
Definition Ybyg kind:=match kind with BalanceRow=>guestFn_add_balance_change|CodeRow=>guestFn_add_code_change|StorageRow=>guestFn_add_storage_write end.
Definition Yatv kind:N:=match kind with CodeRow=>24|_=>40 end.
Definition Yala kind:exp 64:=match kind with BalanceRow=>panLang.Load One(increment(strlit "ad")(n2w 16))|CodeRow=>panLang.Load One(increment(strlit "ad")(n2w 32))|StorageRow=>loc "l" end.
Definition row_fields kind:=match kind with BalanceRow=>Yfsr|CodeRow=>Yeis|StorageRow=>YhcS end.
Definition Y17 kind:=indexed_row_tail(Yatv kind)(Yala kind)(row_fields kind).


Definition row_values {F}kind(s:state 64 F):=match kind with CodeRow=>exists c len,Ya s(strlit "code")c /\Ya s(strlit "code_len")len
| _=>exists payload,FLOOKUP(locals s)(strlit(match kind with BalanceRow=>"post_balance"|_=>"new_value"end))=Some payload /\shape_of payload=Comb[One;One;One;One]end.
End QagK.

Module QbJq.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Import Qb9i QbF9 QcN.
Import Qao QagK Qdy QaU Qax Qch QbJ QcG.
Definition YddW(p:prog 64):=match p with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ f _(Seq(Store _ _) (panLang.Return(Var Local k)))))))=>
bool_decide(f=strlit "lst_push") &&bool_decide(k=strlit "e")|_=>false end.
Definition Yhmi(f:funname):=bool_decide(f=strlit "lst_upsert_idx").
Example upsert_entry_checked:
forallb(YqF YddW Yhmi)(functions guestAst)=true /\
forallb(YaE(YhI YddW(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example upsert_calls_checked:
List.Forall(fun p=>exists kind,p=Y17 kind)(YeS(Qdy.invokes_name(strlit "lst_upsert_idx"))Ybk).
Proof. assert(Sites:YeS(Qdy.invokes_name(strlit "lst_upsert_idx"))Ybk=
[Y17 StorageRow;Y17 BalanceRow;Y17 CodeRow])by(vm_compute;reflexivity).
rewrite Sites;constructor;[exists StorageRow;reflexivity|constructor;[exists BalanceRow;reflexivity|constructor;[exists CodeRow;reflexivity|constructor]]]. Qed.
End QbJq.

Module QbSo.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Import Qb9i QbF9 QcN.
Import Qao QagK Qdy QaU Qax Qch QbJ QcG.
Import QbJq Qg0 QDS QdB.
Definition YkV0 {F}(kind:builder_row_kind)(s:state 64 F)l:=match kind with
|StorageRow=>Ya s(strlit "l")l
|BalanceRow=>exists ad,Ya s(strlit "ad")ad /\Yj s ad 16=panSem.Word l
|CodeRow=>exists ad,Ya s(strlit "ad")ad /\Yj s ad 32=panSem.Word l end.
Lemma YkV1 {F}kind(s:state 64 F)l:eval s(Yala kind)=Some(ValWord l) ->YkV0 kind s l.
Proof. destruct kind;intros E;[exact(YJV s _ 16 l E)|exact(YJV s _ 32 l E)|exact E]. Qed.
End QbSo.

Module Qbwh.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Definition Ya1J(p:prog 64):=match p with
|DecCall _ _ f[panLang.Load _ _;_;_]_=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Definition YbTe(p:prog 64):=match p with
|DecCall k One f[Var Local x]_=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(x=strlit "addr")|_=>false end.
Example account_row_origins:
forallb(YqF Ya1J(fun _=>false))(functions guestAst)=true /\
forallb(YaE(YhI Ya1J YbTe)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YaSU p:YbTe p=true ->exists tail,p=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]tail.
Proof.
destruct p;try discriminate;match goal with |-context[DecCall ?k ?sh ?f ?args ?tail]=>destruct sh,args as[|a rest];try discriminate;destruct rest;try discriminate;destruct a;try discriminate end.
all:match goal with |-context[Var ?vk _]=>destruct vk;try discriminate end.
cbn[YbTe];intro E;repeat rewrite Bool.andb_true_iff in E;destruct E as((K & Name) & X);apply bool_decide_spec in K,Name,X;subst;eauto.
Qed.
Lemma Yhvh {F} root(start caller:state 64 F)q:
code start=Yi ->excludes_site(YhI Ya1J YbTe)(fun _=>true)root=true ->Ya1J root=false ->
reached root start q caller ->Ya1J q=true ->
exists en fin ptr,reached root start(Yh guestFn_bal_ensure_account)en /\
evaluate(Yh guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ptr)),fin) /\
Ya caller(strlit "ad")ptr /\Yl caller=Yl fin.
Proof.
intros C Safe Off At Mark;destruct account_row_origins as(D & Parents).
destruct(Ygb Ya1J YbTe(fun _=>false)D Parents root start caller q C Safe Off At Mark)
as(p & u & Visit & Edge & [Parent|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct(YaSU p Parent)as(tail & ->).
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
all:match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof Enter as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ RetShape|discriminate Look]end.
- discriminate Mark.
- destruct val as[[ptr]| |];try discriminate RetShape.
eexists _,_,_;split;[eapply reached_child;[exact Visit|eapply bound_run;eassumption]|split;[eassumption|split;[apply YaS|reflexivity]]].
Qed.
End Qbwh.

Module QDI.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbJ Qct QaN Qae Qaa.
Import QcG Qlf QT.
Import Qabe Qad Q4I QfO.
Definition YeeQ(p:prog 64):=YaLs p ||YdzW p ||
match p with
|DecCall k _ f[Const n]_=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "alloc") &&(w2n n=?40)
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ f _ _))))=>bool_decide(f=strlit "lst_push")
|_=>false end.
Example builder_list_observed:forallb(YaE YeeQ Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QDI.

Module Qak7.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Import Qbwh.
Import Qiz QDI Qc9 QmG.
Lemma YjhC {F}(s:state 64 F)tab ks ns ord pos size stride cap(hp:word 64):
mapped s ->YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->sourceBase<=w2n hp.
Proof.
intros M((TN & NO & _) & _ & _ & _ & _ & (Dom & _) & _)Bound.
rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;pose proof(YBS _ Dom);lia.
Qed.
Lemma YbU9 {F}(s:state 64 F)tab hp:mapped s ->YhQD s tab hp ->sourceBase<=w2n hp.
Proof.
intros M[(ks & ns & ord & half & Layout & _ & _ & _ & _ & _ & _ & End & _)|
(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _ & _ & _ & _ & _ & _ & End)];
eapply YjhC;eassumption.
Qed.
End Qak7.

Module QcEJ.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qab QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import QmA.
Theorem YiKa {F}(start s t:state 64 F)ad tab1 accounts rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3h s ->
Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
Ym3 s ad accounts 20 24 segments(fun u=>YEP u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached Y3h s YVS caller ->Ya caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->
evaluate(Y3h,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,Yo t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n Yy /\
Ym3 t hp accounts 20 24(YoK segments ad end_fields) (fun u=>YEP u(YoK residents ad end_fields)) /\Ywi t accounts(YEP t(YoK residents ad end_fields)) /\YEP t(YoK residents ad end_fields)ad /\Y43 s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeqV s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(YeUb caller fin rv(proj1 Mc)Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yam _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Yesi s caller ad stop accounts 20 24 3 segments(fun u=>YEP u residents)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Yhvb caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop segments residents(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as Member.
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,YoK segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(YeT3 caller fin ad stop accounts key rv(fun u=>YEP u(YoK residents ad stop)) (YoK segments ad stop)Mc Hc
(Yd7I start caller stop M Base(Yn _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key(YkKr caller stop accounts _ residents ad stop Index)Member Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
split;[exact Result|exists stop,hp;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
change(Ym3(Yl t)hp accounts 20 24(YoK segments ad stop)(fun u=>YEP u(YoK residents ad stop)) /\Ywi(Yl t)accounts(YEP(Yl t)(YoK residents ad stop)) /\YEP(Yl t)(YoK residents ad stop)ad /\Y43 s(Yl t)segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YA in Cell;lia.
Qed.
End QcEJ.

Module Qa39.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ym3 s hp tab size stride segments owns ->Ym3 t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import QcEJ QmA.
Theorem YfpH {F}(start s t:state 64 F)ad accounts key rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YUw s ->
Yo s ad ->sourceBase<=w2n ad<=w2n Yy ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->
Ym3 s ad accounts 20 24 segments(fun u=>YEP u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(YUw,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,Yo t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n Yy /\
Ym3 t hp accounts 20 24(YoK segments ad end_fields) (fun u=>YEP u(YoK residents ad end_fields)) /\Ywi t accounts(YEP t(YoK residents ad end_fields)) /\YEP t(YoK residents ad end_fields)ad /\Y43 s t segments.
Proof.
intros M B Enter H(Low & High)Older Tab Base Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yd7l s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
destruct(YiKa start entry fin ad tab1 accounts rv segments residents M B(Yn _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments(fun u=>YEP u residents)Mem Dom Endian In)Bounds
ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(Yd7H F entry caller(proj1 Me)Here),Ke in K;injection K as <-;exact(conj Fit Query))Fill)
as(Result & end_fields & hp & Ptr & Align & Size & Room & Next & Values & Resident & Kept).
split;[exact Result|exists end_fields,hp;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
change(Ym3(Yl t)hp accounts 20 24(YoK segments ad end_fields)(fun u=>YEP u(YoK residents ad end_fields)) /\Ywi(Yl t)accounts(YEP(Yl t)(YoK residents ad end_fields)) /\YEP(Yl t)(YoK residents ad end_fields)ad /\Y43 s(Yl t)segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qa39.

Module QaZW.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import Qe4 Qc2.
Theorem YcGw {F}(s t:state 64 F)accounts key ptr(owns:word 64->Prop):
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Ywi s accounts owns ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
(owns ptr /\Yl t=Yl s) \/exists entry fin,
reached(Yh guestFn_bal_ensure_account)s YUw entry /\evaluate(YUw,entry)=(Some(panSem.Return(ValWord ptr)),fin) /\
Yl entry=Yl s /\Ya entry(strlit "addr")key /\Yl t=Yl fin.
Proof.
intros M Table Key Owned Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(Yh guestFn_bal_ensure_account)s)Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(YAJ get z _(proj1 M)Call)as Fr.
destruct(YOj _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(YUw,entry)=(Some(panSem.Return(ValWord ptr)),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry)with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(YUw,mid)end=(Some(panSem.Return(ValWord ptr)),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct(_<=?_)in Tail;inversion Tail;subst.
split;[exact(YQM get z accounts key ptr owns(proj1 M)eq_refl eq_refl Owned Call)|rewrite Exit;exact Fr].
Qed.
End QaZW.

Module QajD.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Import Qbwh.
Import Qiz QDI Qc9 QmG.
Import Qx1 QacZ Qo0 Qnd.
Theorem YbbZ {F}(s:state 64 F)hp tab size stride segments owns:
Ym3 s hp tab size stride segments owns ->Yfx6 s tab hp size stride /\Ywi s tab(owns s).
Proof.
intros[Empty|(Live & Rows)].
- destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
split;[left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]];intros b len Bad;contradiction|left;exact Root].
- split.
+ right;destruct Live as(ks & ns & ord & half & pos & next & _ & Rest);exists ks,ns,ord,half,pos,next;split;[exact I|exact Rest].
+ eapply YdEr;[exact Live|eapply YbRF;[|exact Rows]].
intros v H;exact(H s(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma Yd1j {F}(s:state 64 F)hp tab size stride:mapped s ->Yfx6 s tab hp size stride ->sourceBase<=w2n tab.
Proof.
intros M[(ks & ns & ord & half & Layout & _)|(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _)];
destruct Layout as(_ & _ & _ & _ & _ & (Dom & _) & _);rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;exact(proj1(YBS _ Dom)).
Qed.
End QajD.

Module QamV.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Theorem YiBI {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Ym3 s hp accounts 20 24 segments(fun u=>YEP u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',Yo t next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
Ym3 t next accounts 20 24 more(fun u=>YEP u resident') /\YEP t resident' ptr /\
Y43 s t segments /\(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=YoK residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YbbZ s hp accounts 20 24 segments(fun u=>YEP u residents)In)as(Layout & Values).
pose proof(Yd1j s hp accounts 20 24 Ms Layout)as Base.
pose proof(YbU9 s accounts hp Ms Layout)as Low.
destruct(YcGw s t accounts key ptr(YEP s residents)Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,residents;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Ym3(Yl t)hp accounts 20 24 segments(fun u=>YEP u residents));rewrite Fr;exact In|split;[change(YEP(Yl t)residents ptr);rewrite Fr;exact Member|split;[intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity|left;reflexivity]]].
- assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Ym3 entry hp accounts 20 24 segments(fun u=>YEP u residents))by(change(Ym3(Yl entry)hp accounts 20 24 segments(fun u=>YEP u residents));rewrite Pre;exact In).
destruct(YfpH start entry fin hp accounts key(ValWord ptr)segments residents M B(Yn _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Bounds Query Fit Tail)
as(Result & end_fields & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
injection Result as Eq;subst ptr.
exists next,(YoK segments hp end_fields),(YoK residents hp end_fields);split;[change(Yo(Yl t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(Ym3(Yl t)next accounts 20 24(YoK segments hp end_fields)(fun u=>YEP u(YoK residents hp end_fields)));rewrite Exit;exact Next|split].
* change(YEP(Yl t)(YoK residents hp end_fields)hp);rewrite Exit;exact Member.
* split.
-- intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
-- right;exists end_fields;split;[lia|reflexivity].
Qed.

Theorem YfTK {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Ym3 s hp accounts 20 24 segments(fun u=>YEP u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',Yo t next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
Ym3 t next accounts 20 24 more(fun u=>YEP u resident') /\YEP t resident' ptr /\
(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=YoK residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
destruct(YiBI start s t hp accounts key ptr segments residents M B Enter H Al High Older Table Key In Bounds Query Fit Run)
as(next & more & regions & Ptr & A & Grow & Ext & Sized & Index & Lists & Kept & Shape).
exists next,more,regions;exact(conj Ptr(conj A(conj Grow(conj Ext(conj Sized(conj Index(conj Lists Shape))))))).
Qed.
End QamV.

Module QcW3.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import Qe4 Qc2.
Theorem Yhvv {F}(s t:state 64 F)accounts key rv:
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
Yl t=Yl s \/exists entry fin,
reached(Yh guestFn_bal_ensure_account)s YUw entry /\evaluate(YUw,entry)=(Some(panSem.Return rv),fin) /\
Yl entry=Yl s /\Ya entry(strlit "addr")key /\Yl t=Yl fin.
Proof.
intros M Table Key Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(Yh guestFn_bal_ensure_account)s)Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(YAJ get z _(proj1 M)Call)as Fr.
destruct(YOj _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(YUw,entry)=(Some(panSem.Return rv),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry)with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(YUw,mid)end=(Some(panSem.Return rv),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct(_<=?_)in Tail;inversion Tail;subst.
rewrite Exit;exact Fr.
Qed.
End QcW3.

Module QatW.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import QamV Qbwh Qax Qch QaL QrJ.
Definition YaDI {F}(en:state 64 F)frame :=
exists hp accounts key segments residents,
Yo en hp /\ aligned 3 hp /\ w2n hp<=w2n Yy /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ Ya en(strlit "addr")key /\
Ym3 en hp accounts 20 24 segments(fun u=>YEP u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->QrJ.outside_bytes x b len).
Theorem YgTV {F} root(start before caller:state 64 F)q frame ad off width l:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root before ->
excludes_site(YhI Ya1J YbTe)(fun _=>true)root=true ->Ya1J root=false ->
(forall en,reached root before(Yh guestFn_bal_ensure_account)en ->YaDI en frame) ->
reached root before q caller ->Ya1J q=true ->Ya caller(strlit "ad")ad ->
(off=16 /\width=40 \/ off=32 /\width=24) ->Yj caller ad off=Word l ->
exists hp data n cap,Yo caller hp /\w2n l+24<=w2n data /\YAE caller l data hp n cap width frame.
Proof.
intros M B Enter Safe Outside Directory At Mark Ad Field Slot.
destruct(Yhvh root before caller q(proj1(path_mapped _ _ _ _ M Enter))Safe Outside At Mark)
as(en & fin & ptr & Here & Run & Local & Eq).
unfold Ya in Ad,Local;rewrite Ad in Local;injection Local as <-.
destruct(Directory en Here)as(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away).
destruct(YfTK start en fin hp accounts key ad segments residents M B(Yn _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next & more & regions & Ptr & Align & Room & Ext & Sized & Index & Lists & G).
assert(Post:YEP caller regions ad)by(change(YEP(Yl caller)regions ad);rewrite Eq;exact Lists).
assert(One:YJv caller regions ad off width)by(destruct Post as(Bal & Nonce & Code);destruct Field as[(-> & ->)|(-> & ->)];assumption).
destruct(Yc5W caller regions ad off width l next frame One Slot)as(data & n & cap & Before & Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop & Size & ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists next,data,n,cap;split;[change(Yo(Yl caller)next);rewrite Eq;exact Ptr|auto].
Qed.
End QatW.

Module Qaum.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import QamV Qbwh Qax Qch QaL QrJ.
Import QcW3 QatW.
Definition Yaan {F}(en:state 64 F)frame :=
exists hp accounts key segments residents,
Yo en hp /\ aligned 3 hp /\ w2n hp<=w2n Yy /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ Ya en(strlit "addr")key /\
Ym3 en hp accounts 20 24 segments(fun u=>YEP u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->QrJ.outside_bytes x b len) /\(forall x,cells frame x ->exists b len,segments b len /\YA b len x).
Lemma Ybe3 {F}(en:state 64 F)frame:Yaan en frame ->YaDI en frame.
Proof.
intros(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage).
exists hp,accounts,key,segments,residents;exact(conj H(conj A(conj Hi(conj Lo(conj Table(conj Key(conj I(conj Bounds(conj Query(conj Fit(conj Bound Away))))))))))).
Qed.
Theorem Yhvu {F}(start s t:state 64 F)frame rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yaan s frame ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M B Enter(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage)Run a Own.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yhvv s t accounts key rv Ms Table Key Run)as[Fr|(entry & fin & At & Tail & Pre & K & Exit)].
- change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity.
- destruct(YbbZ s hp accounts 20 24 segments(fun u=>YEP u residents)I)as(Layout & Values).
pose proof(Yd1j s hp accounts 20 24 Ms Layout)as Base.
pose proof(YbU9 s accounts hp Ms Layout)as Low.
assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Ym3 entry hp accounts 20 24 segments(fun u=>YEP u residents))by(change(Ym3(Yl entry)hp accounts 20 24 segments(fun u=>YEP u residents));rewrite Pre;exact I).
destruct(YfpH start entry fin hp accounts key rv segments residents M B(Yn _ _ _ _ _ _ Enter At)He(conj Low Hi)Lo Te Base K Ie Bounds Query Fit Tail)
as(_ & last & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
destruct(Coverage a Own)as(b & len & Seg & Cell);change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qaum.

Module Q2K.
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
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9 QbX.
Import Qeb QeB.
Import Qdc QhW Qcb QaLI QjS Qmu Qbg QbM.
Import QF3 Q1P QzI QmA Qx1 Qaum Qaq.
Definition Ye0w {F}(s:state 64 F)hp tab segments regions:=
Yo s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
Ym3 s hp tab 20 24 segments(fun u=>YEP u regions) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall b len,regions b len ->w2n b+len<=w2n hp).


Example fresh_keeps_directory:
forallb(Qah.entry_ok(strlit "bal_accounts")YbHg)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")YbHg Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q2K.

Module Qc4.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Definition YzA:=word 64->account_list_kind->word 64->N->Prop.
Definition YJH(records:word 64->Prop)(zones:YzA)b len:=exists ad k,records ad /\zones ad k b len.
Record account_list_catalog {F}(s:state 64 F)(hp:word 64)(segments:word 64->N->Prop)(records:word 64->Prop)(zones:YzA):Prop:={
catalog_lists:forall ad,records ad ->forall k,YJv s(zones ad k)ad(Yvm k)(Ywv k);
catalog_records:forall ad,records ad ->Ywc segments ad 40;
catalog_coverage:forall ad k b len,records ad ->zones ad k b len ->Ywc segments b len;
catalog_record_apart:forall ad peer k b len,records ad ->records peer ->zones peer k b len ->YS ad 40 b len;
catalog_lists_apart:forall ad peer k j,records ad ->records peer ->(ad<>peer \/k<>j) ->forall b len q size,zones ad k b len ->zones peer j q size ->YS b len q size;
catalog_limit:forall ad k b len,records ad ->zones ad k b len ->w2n b+len<=w2n hp
}.
Lemma YCT {F}(s:state 64 F)(small large:word 64->N->Prop)ad off width:
(forall b len,small b len ->large b len) ->YJv s small ad off width ->YJv s large ad off width.
Proof.
intros Grow(l & d & n & cap & Fld & W & Used & Cap & Width & Order & Before & Span & (b & len & R & L & H) & (q & size & A & L' & H')).
exists l,d,n,cap;split;[exact Fld|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,len;exact(conj(Grow b len R)(conj L H)).
- exists q,size;exact(conj(Grow q size A)(conj L' H')).
Qed.
Theorem YhWh {F}(s:state 64 F)hp tab segments records zones:
Yo s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->88<=w2n tab ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Ym3 s hp tab 20 24 segments(fun _ ad=>records ad) ->account_list_catalog s hp segments records zones ->
Ye0w s hp tab segments(YJH records zones).
Proof.
intros H Name Base Bounds I[Lists RowCover Cover SeparatedRanges Pairs Limit].
split;[exact H|split;[exact Name|split;[exact Base|split;[|split;[exact Bounds|intros b len(ad & k & A & R);exact(Limit ad k b len A R)]]]]].
destruct I as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(YbRF s tab _ _ _ _ Values);intros ad Known u Same.
assert(A:records ad)by(exact(Known s ltac:(unfold Y43;intros;reflexivity))).
assert(All:forall k,YJv u(YJH records zones)ad(Yvm k)(Ywv k)).
{ intros k;apply(YCT u(zones ad k)_ ad _ _);[intros b len R;exists ad,k;auto|].
refine(Ycza s u _ ad k(Lists ad A k)_).
intros x[->|(b & len & R & Cell)].
- destruct(RowCover ad A)as(b & len & R & L & Upper);apply(Same b len _ R).
assert(O:Yvm k<=32)by(destruct k;cbn;lia);specialize(Bounds b len R);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct(Cover ad k b len A R)as(q & size & S & L & U);apply(Same q size x S);unfold YA in *;lia. }
exact(conj(All BalanceList)(conj(All NonceList)(All CodeList))).
Qed.
Definition YcF {F}(s:state 64 F)hp tab segments records zones:=
Yo s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
Ym3 s hp tab 20 24 segments(fun _ ad=>records ad) /\account_list_catalog s hp segments records zones.
Lemma YbVA {F}(s:state 64 F)hp tab segments records zones:
YcF s hp tab segments records zones ->Ye0w s hp tab segments(YJH records zones).
Proof. intros(H & Name & Low & B & Index & Lists);exact(YhWh s hp tab segments records zones H Name Low B Index Lists). Qed.
Import Q1P.
End Qc4.

Module Qagt.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Lemma YegD {F}(s:state 64 F)hp segments records zones ad k x:
account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->YcGv ad k(zones ad k)x ->
exists b len,segments b len /\YA b len x.
Proof.
intros[_ R C _ _ _]Bounds A[->|(b & len & In & Cell)].
- destruct(R ad A)as(b & len & S & L & H);exists b,len;split;[exact S|].
assert(O:Yvm k<=32)by(destruct k;cbn;lia);specialize(Bounds b len S);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct(C ad k b len A In)as(q & n & S & Lo & Hi);exists q,n;split;[exact S|unfold YA in *;lia].
Qed.
Theorem YaF2 {F}(s t:state 64 F)hp(stop:word 64)segments(more:word 64->N->Prop)records zones:
account_list_catalog s hp segments records zones ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
Y43 s t segments ->account_list_catalog t stop more records zones.
Proof.
intros Catalog Grow Bounds Extend Keep.
destruct Catalog as[Lists R C Apart Pairs Limit].
assert(Cover:forall b len,Ywc segments b len ->Ywc more b len)by(intros b len(q & size & S & L & H);exists q,size;auto).
constructor.
- intros ad A k;refine(Ycza s t(zones ad k)ad k(Lists ad A k)_).
intros x X;destruct(YegD s hp segments records zones ad k x ltac:(constructor;assumption)Bounds A X)as(b & len & S & Cell);exact(Keep b len x S Cell).
- intros;apply Cover,R;assumption.
- intros;apply Cover;eapply C;eassumption.
- exact Apart.
- exact Pairs.
- intros ad k b len A B;specialize(Limit ad k b len A B);lia.
Qed.
End Qagt.

Module Qak8.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Theorem YegG {F}(s:state 64 F)hp segments records zones ad peer k j l:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->Yj s ad(Yvm k)=Word l ->
let frame:=Y4p(YcGv peer j(zones peer j))(memory s)in
exists data n cap,w2n l+24<=w2n data /\YAE s l data hp n cap(Ywv k)frame.
Proof.
intros Cat Bounds A P Dist Slot frame;pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
apply(Yc5W s(zones ad k)ad(Yvm k)(Ywv k)l hp frame(Lists ad A k)Slot).
- intros x Read;destruct(YegD s hp segments records zones peer j x Cat Bounds P Read)as(b & len & R & C);specialize(Bounds b len R);unfold YA in C;lia.
- intros x Read b len R;change(YcGv peer j(zones peer j)x)in Read.
destruct Read as[->|(q & size & S & C)].
+ destruct(Rows peer P)as(q & size & Seg & L & H);specialize(Bounds q size Seg).
pose proof(Apart peer ad k b len P A R)as D;assert(O:Yvm j<=32)by(destruct j;cbn;lia).
unfold QrJ.outside_bytes;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct D;[left|right];lia.
+ pose proof(Pairs ad peer k j A P Dist b len q size R S)as D;unfold YA in C;unfold QrJ.outside_bytes;destruct D;[right|left];lia.
Qed.
End Qak8.

Module Qak9.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
Import Q23.
Theorem YlTc {F}(s t:state 64 F)width arg body l data hp count cap frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s arg=Some(ValWord l) ->Ya s(strlit "idx")idx ->
YAE s l data hp count cap width frame ->
(forall(writer fin:state 64 F)ptr,Ya writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n Yy ->evaluate(body,writer)=(Some(panSem.Return rv),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(indexed_row_tail width arg body,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id Layout Writer Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[arg;Const(n2w width);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YcJ3 entry z l data hp count cap width frame idx slot M H High eq_refl eq_refl eq_refl Layout Call)
as(ptr & -> & Fit & Fr).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
intros a Owned;destruct(Fr a Owned)as(Away & SameCell).
change(memory fin a=memory s a);rewrite(Writer writer fin ptr(YaS _ _ _)Same Fit Tail a Away);exact SameCell.
Qed.
Import QagK QaOA QaNi QbF9.
Theorem Yejd {F}kind(s t:state 64 F)l data hp count cap frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s(Yala kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
YAE s l data hp count cap(Yatv kind)frame ->
evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id V Layout Run.
refine(YlTc s t _ _ _ l data hp count cap frame idx rv M H High Arg Id Layout _ Run).
intros writer fin ptr E Same Fit Write;destruct kind.
- destruct V as(payload & V & Ty);apply(YcCR writer fin ptr(strlit "post_balance")payload rv E);try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(Yfky writer fin ptr c len rv E);try assumption;unfold Ya;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(YcCR writer fin ptr(strlit "new_value")payload rv E);try assumption;rewrite Same by discriminate;exact V.
Qed.
End Qak9.

Module Qane.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Theorem YhWX {F}kind(s t:state 64 F)hp segments records zones ad peer k j l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->Yj s ad(Yvm k)=Word l ->Yatv kind=Ywv k ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s(Yala kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
YJv t(zones peer j)peer(Yvm j)(Ywv j).
Proof.
intros Cat Bounds A P Dist Slot W M H High Arg Id V Run.
destruct(YegG s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(data & n & cap & Before & Layout).
rewrite <- W in Layout.
pose proof(Yejd kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
refine(Ycza s t(zones peer j)peer j _ Keep);destruct Cat as[Lists Rows Cover Apart Pairs Limit];exact(Lists peer P j).
Qed.
End Qane.

Module Qal8.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Definition Ya8h(zones:YzA)(ad:word 64)k(updated:word 64->N->Prop):YzA:=
fun p j=>if decide(p=ad /\j=k)then updated else zones p j.
Theorem YfAR {F}(s t:state 64 F)hp(stop:word 64)segments(more:word 64->N->Prop)records zones ad k(updated:word 64->N->Prop):
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
(forall b len,updated b len ->zones ad k b len \/(w2n hp<=w2n b /\w2n b+len<=w2n stop /\Ywc more b len)) ->
YJv t updated ad(Yvm k)(Ywv k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->YJv t(zones p j)p(Yvm j)(Ywv j)) ->
account_list_catalog t stop more records(Ya8h zones ad k updated).
Proof.
intros[Lists Rows Cover Apart Pairs Limit]A Grow Bounds Ext Shape Live Other.
assert(RecLow:forall p,records p ->w2n p+40<=w2n hp)by(intros p R;destruct(Rows p R)as(b & n & B & L & H);specialize(Bounds b n B);lia).
assert(Inc:forall b n,Ywc segments b n ->Ywc more b n)by(intros b n(q & z & Q & L & H);exists q,z;auto).
assert(Dist:forall(p:word 64)(j:account_list_kind),~(p=ad /\j=k) ->ad<>p \/k<>j)by(intros p j N;destruct(decide(ad=p))as[->|D];[right;intro E;apply N;split;congruence|left;exact D]).
constructor.
- intros p P j;unfold Ya8h;destruct(decide _)as[(-> & ->)|N];[exact Live|apply Other;auto].
- intros;apply Inc,Rows;assumption.
- intros p j b n P;unfold Ya8h;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(_ & _ & C)];[apply Inc;exact(Cover ad k b n A Old)|exact C].
+ apply Inc;exact(Cover p j b n P S).
- intros p q j b n P Q;unfold Ya8h;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(L & H & C)];[exact(Apart p ad k b n P A Old)|left;specialize(RecLow p P);lia].
+ exact(Apart p q j b n P Q S).
- intros p q i j P Q D b n c z;unfold Ya8h;destruct(decide(p=ad /\i=k))as[(-> & ->)|N],(decide(q=ad /\j=k))as[(-> & ->)|N'];intros X Y.
+ destruct D;congruence.
+ destruct(Shape b n X)as[B|(L & H & C)];[exact(Pairs ad q k j A Q D b n c z B Y)|right;pose proof(Limit q j c z Q Y);lia].
+ destruct(Shape c z Y)as[B|(L & H & C)];[exact(Pairs p ad i k P A D b n c z X B)|left;pose proof(Limit p i b n P X);lia].
+ exact(Pairs p q i j P Q D b n c z X Y).
- intros p j b n P;unfold Ya8h;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[B|(_ & H & _)];[pose proof(Limit ad k b n A B);lia|exact H].
+ pose proof(Limit p j b n P S);lia.
Qed.
End Qal8.

Module QamI.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qal8.
Theorem YfAv {F}(s t:state 64 F)hp(stop:word 64)segments records zones ad k updated:
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->
((updated=zones ad k /\stop=hp) \/(updated=YoK(zones ad k)hp stop /\w2n hp+24<=w2n stop)) ->
YJv t updated ad(Yvm k)(Ywv k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->YJv t(zones p j)p(Yvm j)(Ywv j)) ->
exists more,(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) /\
account_list_catalog t stop more records(Ya8h zones ad k updated).
Proof.
intros Cat A G B[(-> & ->)|(-> & Size)]Live Other.
- exists segments;split;[left;reflexivity|].
eapply YfAR;[exact Cat|exact A|lia|exact B|auto|intros;left;assumption|exact Live|exact Other].
- exists(YoK segments hp stop);split;[right;auto|].
eapply YfAR;[exact Cat|exact A|exact G|exact B|intros;left;assumption| |exact Live|exact Other].
intros b len[S|(-> & ->)];[left;exact S|right;split;[lia|split;[lia|]]].
exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End QamI.

Module QbSp.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Lemma Yc5Z {F}(s:state 64 F)regions ad off width l hp:
YJv s regions ad off width ->Yj s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
exists d n cap,w2n ad+40<=w2n l /\w2n l+24<=w2n d /\w2n d+cap*width<=w2n hp /\Ywc regions l 24 /\Ywc regions d(cap*width) /\
YAE s l d hp n cap width(Yij(ad+n2w off)%w(Word l)).
Proof.
intros(l' & d & n & cap & Slot & Words & Count & Cap & Width & Order & Before & Span & Head & Buf)Read FieldOff Regions.
rewrite Read in Slot;injection Slot as <-.
assert(Old:w2n d+cap*width<=w2n hp)by(destruct Buf as(b & len & R & _ & End);specialize(Regions b len R);lia).
set(a:=(ad+n2w off)%w);set(frame:=Yij a(Word l)).
assert(A:w2n a=w2n ad+off)by(unfold a;apply Yq;pose proof(w2n_lt l);lia).
assert(Layout:YAE s l d hp n cap width frame).
{ split;[exact Words|split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]].
intros x Own;change(x=a)in Own;subst x;split;[lia|split;[left;lia|]];intros i J Eq;apply(f_equal w2n)in Eq.
change(w2n a=w2n(l+n2w i)%w)in Eq;assert(Small:i<=16)by(destruct J as[<-|[<-|[<-|[]]]];lia).
rewrite(Yq l i)in Eq by(pose proof(w2n_lt d);lia);lia. }
exists d,n,cap;exact(conj Order(conj Before(conj Old(conj Head(conj Buf Layout))))).
Qed.
End QbSp.

Module QbNH.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaY.
Import Qah Qdc.
Definition YiX7:=Eval vm_compute in call_closure 5000[] [strlit "memcpy"].
Definition Yf4r f:=existsb(fun k=>bool_decide(k=f))YiX7.
Example growth_copy_heap_closed:forallb(Qah.entry_ok(strlit "heap_ptr")Yf4r)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yjus {F}(s t:state 64 F)hp count width:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->
Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w count) ->
evaluate(YbgK,s)=(None,t) ->
Yo t(Yaa hp(n2w(width*count*2))) /\w2n hp+width*count*2<=w2n(Yaa hp(n2w(width*count*2)))<=w2n Yy.
Proof.
intros M H High Fit Es Cap Run;cbv[YbgK Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(Yb4x s t _ e tail _ hp M H High A Run)as(b & fin & Mb & Lb & Mem & Ptr & Room & Lim & Tail & Mt & G & _);
unfold Yo;rewrite G,(Yao _ _ growth_copy_heap_closed(tail,b) (proj1 Mb)eq_refl _ _ Tail);rewrite w2n_n2w,N.mod_small in Room by exact Fit;auto end.
Qed.
End QbNH.

Module QM6.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QbNH Qah.
Theorem YbiO {F}(s t:state 64 F)l hp count cap width rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->cap<dimword 64 ->count<=cap ->width*cap*2<dimword 64 ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Yj s l 8=Word(n2w count) ->Yj s l 16=Word(n2w cap) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let stop:=if spare then hp else Yaa hp(n2w(width*cap*2))in
Yo t stop /\w2n hp+(if spare then 0 else width*cap*2)<=w2n stop<=w2n Yy.
Proof.
intros M H Lim Fit Counts Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(c:=n2w cap:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(YsV s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(YsV one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l /\Ya entry(strlit "n")n /\Ya entry(strlit "cap")c /\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
assert(Mg:mapped g)by(eapply YP;[exact Guard|exact M]).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(GuardTest:(n<+c)%w=(count<?cap))by(unfold n,c;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity).
rewrite GuardTest in Guard;cbn zeta.
lazymatch type of Tail with evaluate(?p,g)=_=>assert(HeapTail:forall stop,Yo g stop ->Yo last stop)
by(intros stop P;unfold Yo;rewrite(Yao _ _ growth_copy_heap_closed(p,g) (proj1 Mg)eq_refl _ _ Tail);exact P)end.
destruct(count<?cap)eqn:Spare;cbn iota in Guard.
- change(evaluate(Skip,entry)=(None,g))in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
split;[apply HeapTail;exact H|lia].
- apply N.ltb_ge in Spare;assert(count=cap)by lia;subst count.
destruct(Yjus entry g hp cap width M H Lim Room Se Ce Guard)as(P & Span);split;[apply HeapTail;exact P|exact Span].
Qed.
End QM6.

Module Qb2B.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import QcrU Qbo9.
Import QM6 QbNH Qah.
Definition pushed_end(hp:word 64)(count cap width:N):=if count<?cap then hp else Yaa hp(n2w(width*cap*2)).
Theorem YhCW {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
YAE s l data hp count cap width frame ->evaluate(Ybmn,s)=(Some(panSem.Return rv),t) ->
Yo t(pushed_end hp count cap width) /\w2n hp+(if count<?cap then 0 else width*cap*2)<=w2n(pushed_end hp count cap width)<=w2n Yy.
Proof.
intros M H High L W((D & Nn & K) & Count & Cap & Width & Span & Apart)E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
destruct(YbiO entry z l hp count cap width slot M H High(proj1 Fit)Count(proj2 Fit)eq_refl eq_refl Nn K Call)as(Ptr & Room).
split;[|exact Room];change(Yo last(pushed_end hp count cap width)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold Yo;rewrite(Yao _ _ growth_copy_heap_closed(p,en) (proj1(YP _ _ _ _ Call M))eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qb2B.

Module Qala.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbo9 Qpi.
Import QcW2.
Import Qb2B.
Theorem Yhmj {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n data+cap*width<=w2n hp ->YAE s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base used slots,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\w2n l+24<=w2n base /\w2n base+slots*width<=w2n stop /\
((base=data /\slots=cap /\stop=hp) \/(base=hp /\slots=cap*2 /\stop=Yaa hp(n2w(width*cap*2)))) /\
(used=count \/used=count+1) /\YAE t l base stop used slots width frame.
Proof.
intros M H High L W Id BelowL OldSpan Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(YsV s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsV _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq YRo Ybmn,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data /\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l /\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YRo,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
pose proof(YIJ YRo eq_refl start z _(proj1 M)R)as Fr.
exists hp,data,count,cap;split;[change(Yo(Yl z)hp);rewrite Fr;exact H|split;[lia|split;[exact BelowL|split;[exact OldSpan|split;[left;auto|split;[now left|]]]]]].
change(YAE(Yl z)l data hp count cap width frame);rewrite Fr;exact Layout.
- pose proof(YIJ YRo eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybl(strlit "l")YRo eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybl(strlit "esz")YRo eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybl(strlit "idx")YRo eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yo q hp)by(unfold Yo;rewrite G;exact H).
assert(Aq:YAE q l data hp count cap width frame)by(unfold YAE,YfF,Yj;rewrite Mem;exact Layout).
pose proof(YP _ _ _ _ R M)as Mq.
destruct(YfqB q z l data hp count cap width frame idx rv Mq Hq High Lq Wq Iq BelowL ltac:(nia)Aq Final)as(_ & Below & Post).
destruct(YhCW q z l data hp count cap width frame rv Mq Hq High Lq Wq Aq Final)as(Ptr & Room).
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,data,(count+1),cap;split;[exact Ptr|split;[lia|split;[exact Below|split;[exact OldSpan|split;[left;auto|split;[now right|exact(Post hp(N.le_refl _))]]]]]].
+ exists(Yaa hp(n2w(width*cap*2))),hp,(count+1),(cap*2);split;[exact Ptr|split;[nia|split;[exact Below|split;[nia|split;[right;auto|split;[now right|apply Post;nia]]]]]].
Qed.
End Qala.

Module Qdoo.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA QbSp QaiQ Qala Q23.
Theorem YkKD {F}(s t:state 64 F)regions ad off width l hp idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
YJv s regions ad off width ->Yj s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr stop more,rv=ValWord ptr /\w2n l+24<=w2n ptr /\w2n ptr+width<=w2n Yy /\Yj t ad off=Word l /\Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\
((more=regions /\stop=hp) \/(more=YoK regions hp stop /\w2n hp+2*width<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\YJv t more ad off width.
Proof.
intros M H High L W I Resident Read FieldOff Regions Run.
destruct(Yc5Z s regions ad off width l hp Resident Read FieldOff Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=Yij a(Word l))in *.
destruct(YcJ3 s t l d hp n cap width frame idx rv M H High L W I Layout Run)as(ptr & Rv & End & Keep).
assert(Value:Yj t ad off=Word l)by(change(memory t a=Word l);rewrite(proj2(Keep a eq_refl));exact Read).
destruct(Yfx8 s t l d hp n cap width frame idx rv M H High L W I Before ltac:(pose proof(proj1(proj2 Layout));nia)Layout Run)
as(p & base0 & used0 & cap0 & Rv' & Lower & Start & _);rewrite Rv in Rv';injection Rv' as <-.
assert(Above:w2n l+24<=w2n ptr)by lia.
destruct(Yhmj s t l d hp n cap width frame idx rv M H High L W I Before Old Layout Run)
as(stop & base & used & slots & Ptr & Grow & Below & Fit & Shape & Change & Layout').
destruct Layout' as(Words' & Count' & Cap' & Width' & Span' & _).
destruct Shape as[(-> & -> & ->)|(-> & -> & Size)].
- exists ptr,hp,regions;split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[left;auto|split;[exact Regions|]]]].
exists l,d,used,cap;auto 12.
- exists ptr,stop,(YoK regions hp stop);split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[right;split;[reflexivity|pose proof(proj1(proj2(proj2 Layout)));nia]|split]]].
+ intros b len[R|(-> & ->)];[specialize(Regions b len R)|];lia.
+ exists l,hp,used,(cap*2);split;[exact Value|split;[exact Words'|split;[exact Count'|split;[exact Cap'|split;[exact Width'|split;[exact Order|split;[exact Below|split;[exact Span'|split]]]]]]]].
* destruct Head as(b & len & R & Low & HeadEnd);exists b,len;split;[left;exact R|auto].
* exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qdoo.

Module Qanf.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Import QagK Qb9i QmA Qdoo Qah QbNH QzI QbF9.
Theorem YlTh {F}kind(s t:state 64 F)regions ad off l hp idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s(Yala kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
YJv s regions ad off(Yatv kind) ->Yj s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
exists stop more,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\((more=regions /\stop=hp) \/(more=YoK regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\Yj t ad off=Word l /\YJv t more ad off(Yatv kind).
Proof.
intros M H High Arg Id V Resident Cell Off Regions Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[Yala kind;Const(n2w(Yatv kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YkKD entry z regions ad off(Yatv kind)l hp idx slot M H High eq_refl eq_refl eq_refl Resident Cell Off Regions Call)
as(ptr & stop & more & -> & Lower & Fit & Field & Ptr & Grow & Shape & Bounded & Live).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Keep:forall a,outside_bytes a ptr(Yatv kind) ->memory fin a=memory writer a).
{ destruct kind.
- destruct V as(payload & V & Ty);apply(YcCR writer fin ptr(strlit "post_balance")payload rv(YaS _ _ _));try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(Yfky writer fin ptr c len rv(YaS _ _ _));try assumption;unfold Ya;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(YcCR writer fin ptr(strlit "new_value")payload rv(YaS _ _ _));try assumption;rewrite Same by discriminate;exact V. }
assert(Key:keeps_key(strlit "heap_ptr")Yf4r(row_fields kind)=true)by(destruct kind;reflexivity).
assert(P:Yo fin stop)by(unfold Yo;rewrite(Yao _ _ growth_copy_heap_closed(_,writer) (proj1(YP _ _ _ _ Call M))Key _ _ Tail);exact Ptr).
destruct Live as(l' & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf);rewrite Field in Slot;injection Slot as <-.
assert(Ct:Yj fin ad off=Word l).
{ unfold Yj;rewrite Keep;[exact Field|left;rewrite Yq by(pose proof(w2n_lt l);lia);lia]. }
assert(Header:forall i,i<=16 ->Yj fin l i=Yj z l i).
{ intros i Bound;unfold Yj;rewrite Keep;[reflexivity|left;rewrite Yq by(pose proof(w2n_lt d);lia);lia]. }
exists stop,more;split;[exact P|split;[exact Grow|split;[destruct Shape as[S|(S & G)];[left;exact S|right;split;[exact S|destruct kind;cbn in G;lia]]|split;[exact Bounded|split;[exact Ct|]]]]].
exists l,d,n,cap;split;[exact Ct|split;[change(YfF fin l d n cap);unfold YfF;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
End Qanf.

Module QcW4.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Q3T.
Theorem YegF {F}(s t:state 64 F)hp segments records zones ad peer k j l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->Yj s ad(Yvm k)=Word l ->
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Ywv k)) ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
YJv t(zones peer j)peer(Yvm j)(Ywv j).
Proof.
intros Cat Bounds A P Dist Slot C L W Run.
destruct(YegG s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
refine(Ycza s t(zones peer j)peer j _ _).
- destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer P j).
- intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:Ywv k+32<dimword 64 /\w2n d+n*Ywv k<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(YbDl s t l d n(Ywv k)rv C L W D Nn Width(proj1 Small)(proj2 Small)Run a(Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End QcW4.

Module Qdop.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import QY Qak Q3T.
Theorem YkGM {F}(s t:state 64 F)l data i n width ret:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(Ybxy,s)=(Some(panSem.Return ret),t) ->
Yj t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L P I Nn W Less Pos Small Fit E.
destruct(YaB YbP6 _ s t ret eq_refl E)as(u & Move & Tail).
destruct(Yg64 s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(YaB Yc9A _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u Ybxx=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold Ybxx;cbn[eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(YbE u z _ _ _ _ A V Store)as(_ & Updated & _).
rewrite <-n2w_sub in Updated by lia;exact Updated.
Qed.
Theorem YkGK {F}(l data:word 64)n width:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
forall i(s t:state 64 F)r,i<=n ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->
Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
evaluate(While remove_guard Yad6,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->Yj t l 8=match r with None=>Yj s l 8|_=>panSem.Word(n2w(n-1))end.
Proof.
intros Pos Small Fit i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(Yad6,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(YdRw(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;exact(YkGM(dec_clock s)u l data i n width _ C L P Id Nn W Lt Pos Small Fit Case).
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qdop.

Module QakP.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Qae Qad QY Qak Q3T Qdop QrJ QfB QaL Qat.
Theorem YhRo {F}(s t:state 64 F)l data n width ret:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
Yj t l 8=panSem.Word(n2w n) \/Yj t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L W D Nn Pos Small Fit E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(Yaeb s l 8(n2w n)count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(Yaeb _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard Yad6)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard Yad6,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->Yj u l 8=match r with None=>Yj s l 8|_=>panSem.Word(n2w(n-1))end).
{ intros q r Run Flow;apply(YkGK l data n width Pos Small Fit 0 start q r ltac:(lia)C);try assumption;
unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard Yad6,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;right;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;left;change(Yj q l 8=panSem.Word(n2w n));rewrite(H q _ R(or_introl eq_refl));exact Nn.
Qed.
Theorem YgSu {F}(s t:state 64 F)l data hp count cap width frame rv:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
w2n l+24<=w2n data ->YAE s l data hp count cap width frame ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
exists used,(used=count \/used=count-1) /\YAE t l data hp used cap width frame.
Proof.
intros C L W Below((D & Nn & K) & Size & Cap & Width & Span & Apart)Run.
assert(Small:width+32<dimword 64 /\w2n data+count*width<=dimword 64).
{ change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
pose proof(YbDl s t l data count width rv C L W D Nn Width(proj1 Small)(proj2 Small)Run)as Keep.
assert(Header:forall off,off=0 \/off=16 ->Yj t l off=Yj s l off).
{ intros off[->| ->];unfold Yj;apply Keep;try(intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate);left;rewrite Yq by(pose proof(w2n_lt data);lia);lia. }
destruct(YhRo s t l data count width rv C L W D Nn Width(proj1 Small)(proj2 Small)Run)as[H|H];
[exists count|exists(count-1)];split;try solve[auto];split.
all:try(unfold YfF;rewrite(Header 0(or_introl eq_refl)),(Header 16(or_intror eq_refl));exact(conj D(conj H K))).
all:split;[lia|exact(conj Cap(conj Width(conj Span Apart)))].
Qed.
End QakP.

Module QcrV.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QbSp QakP Q3T.
Theorem YkKC {F}(s t:state 64 F)regions ad off width l(hp:word 64)rv:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
YJv s regions ad off width ->Yj s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
YJv t regions ad off width.
Proof.
intros C L W Resident Read Off Regions Run.
destruct(Yc5Z s regions ad off width l hp Resident Read Off Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=Yij a(Word l))in *.
destruct(YgSu s t l d hp n cap width frame rv C L W Before Layout Run)as(used & Count & (Words & Size & Cap & Width & Span & _)).
destruct Layout as((D & Nn & K) & Used & _ & _ & _ & Apart).
destruct(Apart a eq_refl)as(_ & Away & Different).
assert(Small:width+32<dimword 64 /\w2n d+n*width<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
pose proof(YbDl s t l d n width rv C L W D Nn Width(proj1 Small)(proj2 Small)Run a(Different 8 ltac:(cbn;auto))ltac:(destruct Away;[left;assumption|right;nia]))as Keep.
exists l,d,used,cap;split;[change(memory t a=Word l);rewrite Keep;exact Read|exact(conj Words(conj Size(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))].
Qed.
End QcrV.

Module QanC.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import QcW4 QcrV.
Theorem YhWV {F}(s t:state 64 F)hp segments records zones ad k l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->Yj s ad(Yvm k)=Word l ->
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Ywv k)) ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
account_list_catalog t hp segments records zones.
Proof.
intros Cat B A Slot C L W Run;pose proof Cat as[Lists Rows Cover Apart Pairs Limit];constructor;try assumption.
intros peer P j;destruct(decide(ad=peer))as[<-|D],(decide(k=j))as[<-|J].
- apply(YkKC s t(zones ad k)ad(Yvm k)(Ywv k)l hp rv C L W(Lists ad A k)Slot ltac:(destruct k;cbn;lia)(fun b len Own=>Limit ad k b len A Own)Run).
- exact(YegF s t hp segments records zones ad ad k j l rv Cat B A P(or_intror J)Slot C L W Run).
- exact(YegF s t hp segments records zones ad peer k k l rv Cat B A P(or_introl D)Slot C L W Run).
- exact(YegF s t hp segments records zones ad peer k j l rv Cat B A P(or_introl D)Slot C L W Run).
Qed.
End QanC.

Module Qav7.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import QzI QkA Qx1 QaO QrJ.
Definition Ygxj(segments:word 64->N->Prop) (hp x:word 64):=
w2n x+8<=w2n hp /\forall b len,segments b len ->QrJ.outside_bytes x b len.
Theorem Ydn4 {F}(s t:state 64 F)heap stop tab size stride lanes segments more(records:word 64->Prop):
Ym3 s heap tab size stride segments(fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->YkQ size ->
(more=segments \/more=YoK segments heap stop) ->
(forall x,Ygxj segments heap x ->memory t x=memory s x) ->
Ym3 t stop tab size stride more(fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
Yvl segments tab stride ks ns ord cap ->forall b len a,Ytq tab ks ns ord cap stride b len ->YA b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Sep b len a Seg C;apply Same;split.
- pose proof(QzI.table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);unfold YA in C;lia.
- intros q n Q;destruct(Sep q n Q)as(T & K & Nn & O);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YA in C;unfold QrJ.outside_bytes;[destruct T|destruct K|destruct Nn|destruct O];first[left;lia|right;lia]. }
assert(Widen:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
Yvl segments tab stride ks ns ord cap ->Yvl more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold Ynz;repeat split;right;lia. }
assert(Move:forall v,YacP s segments(fun _ p=>records p)v ->YacP t more(fun _ p=>records p)v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(YMd s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
unfold Yj;apply(Cell ks ns ord _ _ Layout End Sep tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YA;destruct Layout as((Nf & Nr & _) & Kf & Kr & _);rewrite Yq by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:YxL t tab ks ns ord size stride(2*half)pos next).
{ apply(YaHm s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
exact(Cell ks ns ord pos(2*half)Layout End Sep). }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Yb5u s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(YbJ ns i(n2w k))=memory s(YbJ ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos(2*half)Layout End Sep ns((2*half+1)*32)_(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YA;rewrite(YqO ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold Yfa in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.
End Qav7.

Module QcEK.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qav7.
Theorem Yegu {F}(s:state 64 F)hp segments records zones ad k l:
account_list_catalog s hp segments records zones ->records ad ->Yj s ad(Yvm k)=Word l ->
let frame:=Y4p(Ygxj segments hp)(memory s)in
exists data n cap,w2n l+24<=w2n data /\YAE s l data hp n cap(Ywv k)frame.
Proof.
intros[Lists Rows Cover Apart Pairs Limit]A Slot frame.
apply(Yc5W s(zones ad k)ad(Yvm k)(Ywv k)l hp frame(Lists ad A k)Slot).
- intros a[Bound _];exact Bound.
- intros a[_ Outside]b len Z;destruct(Cover ad k b len A Z)as(q & n & Q & L & H).
specialize(Outside q n Q);unfold QrJ.outside_bytes in *;destruct Outside;[left|right];lia.
Qed.
End QcEK.

Module QanU.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import QcW4 QcrV.
Import QanC QcEK Qav7 Q3T.
Theorem YiuV {F}(s t:state 64 F)hp segments records zones tab ad k l rv:
Ym3 s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->Yj s ad(Yvm k)=Word l ->
mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Ywv k)) ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
Ym3 t hp tab 20 24 segments(fun _ p=>records p) /\account_list_catalog t hp segments records zones.
Proof.
intros Index Cat B A Slot M L W Run;split;[|exact(YhWV s t hp segments records zones ad k l rv Cat B A Slot(proj1 M)L W Run)].
destruct(Yegu s hp segments records zones ad k l Cat A Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
eapply(Ydn4 s t hp hp tab 20 24 3 segments segments records Index(N.le_refl _));[rewrite(proj2 M);exact(proj2(YP _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|left;reflexivity|].
intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:Ywv k+32<dimword 64 /\w2n d+n*Ywv k<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(YbDl s t l d n(Ywv k)rv(proj1 M)L W D Nn Width(proj1 Small)(proj2 Small)Run a(Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End QanU.

Module Qa4a.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Definition Y69(records:word 64->Prop)(ad p:word 64):=p=ad \/records p.
Definition Yazz(zones:YzA)(ad:word 64)(fresh:account_list_kind->word 64->N->Prop):YzA:=
fun p k=>if decide(p=ad)then fresh k else zones p k.
Theorem YfAj {F}(s:state 64 F)ad stop segments records zones fresh:
account_list_catalog s ad segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n ad) ->
w2n ad+40<=w2n stop ->
(forall k,YJv s(fresh k)ad(Yvm k)(Ywv k)) ->
(forall k b len,fresh k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) ->
(forall k j,k<>j ->forall b len q size,fresh k b len ->fresh j q size ->YS b len q size) ->
account_list_catalog s stop(YoK segments ad stop)(Y69 records ad)(Yazz zones ad fresh).
Proof.
intros[Lists RecordCover Cover Apart Pairs Limit]Bounds Room New NewBounds NewPairs.
assert(RecLow:forall p,records p ->w2n p+40<=w2n ad).
{ intros p P;destruct(RecordCover p P)as(b & len & R & L & H);specialize(Bounds b len R);lia. }
assert(Inside:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->Ywc(YoK segments ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
assert(OldCover:forall b len,Ywc segments b len ->Ywc(YoK segments ad stop)b len).
{ intros b len(q & size & R & L & H);exists q,size;split;[left;exact R|auto]. }
assert(Old:forall p,Y69 records ad p ->p<>ad ->records p)by(intros p[->|R]N;congruence).
constructor.
- intros p In k;unfold Yazz;destruct(decide(p=ad))as[->|N];[apply New|apply Lists;auto].
- intros p[->|R];[apply Inside;lia|apply OldCover,RecordCover;exact R].
- intros p k b len In;unfold Yazz;destruct(decide(p=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);apply Inside;lia.
+ apply OldCover;exact(Cover p k b len(Old p In N)S).
- intros p q k b len P Q;unfold Yazz;destruct(decide(q=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);destruct P as[->|P];[left;lia|specialize(RecLow p P);left;lia].
+ specialize(Old q Q N)as A;destruct P as[->|P];[specialize(Limit q k b len A S);right;lia|exact(Apart p q k b len P A S)].
- intros p q k j P Q Different b len c size;unfold Yazz;destruct(decide(p=ad))as[->|N],(decide(q=ad))as[->|N'];intros X Y.
+ apply(NewPairs k j ltac:(tauto)b len c size X Y).
+ specialize(NewBounds k b len X);pose proof(Limit q j c size(Old q Q N')Y);right;lia.
+ specialize(NewBounds j c size Y);pose proof(Limit p k b len(Old p P N)X);left;lia.
+ exact(Pairs p q k j(Old p P N)(Old q Q N')Different b len c size X Y).
- intros p k b len P;unfold Yazz;destruct(decide(p=ad))as[->|N];intro S.
+ exact(proj2(NewBounds k b len S)).
+ pose proof(Limit p k b len(Old p P N)S);lia.
Qed.
End Qa4a.
